"""Reviewer's attacks on the start-data class: own images, own modules. Prints one line per case: OK or WRONG."""
import sys,pathlib,json,tempfile,os
R=pathlib.Path(__file__).resolve().parents[2]; H=pathlib.Path(__file__).parent; sys.path.insert(0,str(R))
from tools.prove import core
import importer
SIG={'params':[{'kind':'u32'}],'returns':'u32'}
def con(k,pre='true',more=''): return f"""import CC2Lean
open CC2Lean
namespace g
def pre (i : In) : Bool := match i.scalars, i.regions with | [_], [] => {pre} | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with | [x], [] => o.ret.toNat == (x.toNat + {k}) % 2 ^ 32 | _, _ => false
def contract : Contract := ⟨pre, post⟩
end g
{more}"""
bad=0
def say(what,got,want):
    global bad; ok=got==want if not callable(want) else want(got); bad+=not ok; print('OK   ' if ok else 'WRONG',what,'->',got,flush=True)
def run(t,elf,p,text,**kw):
    (t/'c.lean').write_text(text)
    _,before=core.prepare(t,H/f'{elf}-{p}.elf',p,SIG,t/'c.lean','Proof.Image','Proof.Contract')
    data='  data := []\n' not in (t/'Proof/Image.lean').read_text()
    row,log,_=core.decide(t,'Proof.Image','Proof.Contract','g.contract',before,data=data,**kw)
    return row,log,before
tmp=lambda:tempfile.TemporaryDirectory()
mods=lambda t:sorted(f.name for f in (t/'Proof').glob('Image_*.olean'))
short=lambda r:(r['label'],r.get('claim'),r.get('cause'),r.get('start'),r.get('any_data'))
for p in('armv7m','armv6m'):
    for elf,k,want in (('kiln_step',41,'start-data'),('kiln_vault',77,'start-data'),('kiln_tick',0,'unconditional'),('kiln_none',3,'unconditional'),('kiln_step',42,'contradicted'),('park_step',41,'conditional')):
        with tmp() as d:
            t=pathlib.Path(d); row,log,_=run(t,elf,p,con(k)); say(f'{p} {elf} +{k}',short(row)+(row['seconds'],mods(t)),lambda g:g[0]==want and (want in('start-data','conditional') or not any('start' in m for m in g[-1])))
            if row['label']!=want: print(log[-1500:])
p='armv7m'
with tmp() as d:
    t=pathlib.Path(d); row,log,_=run(t,'kiln_step',p,con(41,'false')); say('a precondition that no input meets, true otherwise',short(row),lambda g:g[0]=='inconclusive')
with tmp() as d:
    t=pathlib.Path(d); row,log,_=run(t,'kiln_step',p,con(40,'false')); say('a precondition that no input meets, false otherwise',short(row),lambda g:g[0]=='inconclusive')
# image text whose list differs from the ELF, through the tool
real=core.lean_module
for what,f in (('a section dropped from the image module',lambda s:s[:s.index('def startData')]+'def startData : List Chunk := [⟨0x20000000#32, 12, [0x800000000700000029]⟩]\n'+s[s.index('\n\ndef signature') if '\n\ndef signature' in s else s.index('\ndef signature'):]),):
    core.lean_module=lambda *a:f(real(*a))
    with tmp() as d:
        try: r=short(run(pathlib.Path(d),'kiln_step',p,con(41))[0])
        except core.Unprepared as e: r=('refused',str(e)[:140])
        say(what,r,lambda g:g[0]=='refused')
core.lean_module=real
# a contract file that rewrites the compiled image while Lean compiles it
with tmp() as d:
    t=pathlib.Path(d); f=t/'Proof/Image.olean'
    try: r=short(run(t,'kiln_step',p,con(41,more=f'#eval (do IO.FS.writeFile "{f}.x" "" ; let b ← IO.FS.readBinFile "{f}"; IO.FS.writeBinFile "{f}" (b.push 0) : IO Unit)\n').replace('import CC2Lean\n','import CC2Lean\nimport Lean\n'))[0])
    except SystemExit as e: r=('stopped',str(e)[:90])
    say('a contract that changes the compiled image',r,lambda g:g[0]=='stopped')
# hand-made theorems
with tmp() as d:
    t=pathlib.Path(d); row,log,before=run(t,'kiln_step',p,con(41)); assert row['label']=='start-data',log
    ST,ME,CS,CA=[(f'Proof.Image_{a}',f'Proof.Image.{b}') for a,b in(('start','start'),('meets','meets'),('callable_start','callable'),('callable','callable'))]
    img=(t/'Proof/Image.lean').read_text(); body=img[img.index('def startData'):]; lst=body[body.index('[')+1:body.index(']\n')]; items=lst.split(',\n')
    C=lambda l,c='g.contract',i='image':f'MeetsContractStartData {i} {l} signature {c}'
    by='MeetsContract.startData (by decide +kernel) meets'
    lit=lambda xs:'['+',\n'.join(xs)+']'
    cases={
     'only the section that the function reads':(f'theorem t : {C("(startData.take 1)")} := {by}','conditional'),
     'one unreached section missing, by a written list':(f'theorem t : {C(lit(items[:3]))} := {by}','conditional'),
     'the right list written out again':(f'theorem t : {C(lit(items))} := {by}','conditional'),
     'a wrong byte that the function does not read':(f'theorem t : {C(lit([items[0].replace("0x8","0x9",1)]+items[1:]))} := {by}','conditional'),
     'only the four reached bytes':(f'theorem t : {C("[⟨0x20000000#32, 4, [0x29]⟩]")} := {by}','conditional'),
     'the empty list for a function that needs the data':(f'theorem t (h : {C("[]")}) : {C("[]")} := h','conditional'),
     'a premise about a register, written out':(f'theorem t : ∀ (i : CC2Lean.In) (l : Layout) (s : State), g.contract.pre i = true → Fits image signature i l → EntryAnyData image signature i l s → StartData startData s → s.r 4 = 0 → ∃ n s1, run (callConfig image signature i l) l.ret n s = .done s1 ∧ Exit image signature g.contract i l s s1 := fun i l s a b c d _ => start i l s a b c d','refused'),
     'the right statement unfolded':(f'theorem t : ∀ (i : CC2Lean.In) (l : Layout) (s : State), g.contract.pre i = true → Fits image signature i l → EntryAnyData image signature i l s → StartData startData s → ∃ n s1, run (callConfig image signature i l) l.ret n s = .done s1 ∧ Exit image signature g.contract i l s s1 := start','refused'),
     'another contract':(f'def easy : CC2Lean.Contract := ⟨fun _ => false, fun _ _ => true⟩\ntheorem t : {C("startData","easy")} := fun _ _ _ h => nomatch h','refused'),
     'another image':(f'def im2 : Image := {{ image with data := [] }}\ntheorem t (h : {C("startData",i="im2")}) : {C("startData",i="im2")} := h','refused'),
     'two premises':(f'theorem t : StartData startData s0 → {C("startData")} := fun _ => start'.replace('theorem t','def s0 : State := entryState image signature ⟨[],[]⟩ ⟨[],0,0⟩ (fun _ => 0) {} (fun _ => 0)\ntheorem t'),'conditional'),
     'False in front':(f'theorem t : False → MeetsContractAnyData image signature g.contract := fun h => h.elim','conditional'),
     'an axiom':(f'axiom cheat : {C("startData")}\ntheorem t : {C("startData")} := cheat','refused'),
     'sorry':(f'theorem t : {C("startData")} := sorry','refused'),
     'a definition instead of a theorem':(f'def t : Nat := 0','refused'),
     'a conjunction that holds the claim':(f'theorem t : {C("startData")} ∧ True := ⟨start, trivial⟩','refused'),
     'universe-polymorphic copy':(f'theorem t.{{u}} (_ : Sort u) : {C("startData")} := start','refused'),
     'the claim itself again (control)':(f'theorem t : {C("startData")} := start','start-data')}
    for k,(w,(b,want)) in enumerate(cases.items()):
        m=f'Proof.Own{k}'; o,_,_,why=core.compile_module(t,m,f'import CortexM.Prove\nimport Proof.Image_start\nnamespace Proof.Image\nopen CortexM.Machine\nset_option maxRecDepth 100000\n{b}\nend Proof.Image\n',120)
        if why: say('DOES NOT COMPILE '+w,o[:600],None); continue
        got,o,_=core.judge(t,'Proof.Image','Proof.Contract','g.contract','prove',[(m,'Proof.Image.t'),ST,ME,CS],before)
        say(w,(got[0][0],got[0][2],got[0][3]) if not isinstance(got,str) else ('-','refused',o.strip()[:110]),lambda g:g[1]==want)
    J=lambda a,*x:(lambda g:(g[0][0][2:4]) if not isinstance(g[0],str) else ('refused',g[1].strip()[:100]))(core.judge(t,'Proof.Image','Proof.Contract','g.contract',a,list(x),before))
    say('start with the plain witness only',J('prove',ST,CA),('conditional','no input is shown to fit beside the start data'))
    say('start alone',J('prove',ST),lambda g:g[0]=='refused'); say('meets with the plain witness',J('prove',ME,CA),lambda g:g[0]=='conditional')
    say('start in an attempt to refute',J('refute',ST,CS),lambda g:g[0]=='refused'); say('no attempt named',J('unconditional',ST,CS),lambda g:g[0]=='refused')
    say('the witness first',J('prove',CS,ST),lambda g:g[0]=='refused')
# an image without a list, for which the contract file brings its own list under the generated name
raw=bytearray((H/'kiln_step-armv7m.elf').read_bytes()); import struct
so,=struct.unpack_from('<I',raw,32); sz,n=struct.unpack_from('<HH',raw,46)
for k in range(n):
    if struct.unpack_from('<I',raw,so+sz*k+12)[0]==0x2000000c: struct.pack_into('<I',raw,so+sz*k+8,0x403)
(H/'tls_step-armv7m.elf').write_bytes(raw)
with tmp() as d:
    t=pathlib.Path(d); own='def Proof.Image.startData : List CortexM.Machine.Chunk := [⟨0x20000000#32, 4, [0x29]⟩]\n'
    row,log,before=run(t,'tls_step',p,con(41,more=own).replace('import CC2Lean\n','import CC2Lean\nimport CortexM.Machine.StartData\n'))
    say('thread-local section, list brought by the contract: the row',short(row),lambda g:g[0]=='conditional' and 'thread-local' in g[3])
    for a,x in(('start',core.start_text('Proof.Image','g.contract')),('callable_start',core.callable_text('Proof.Image','Proof.Contract','g.contract',None,True))):
        o,_,_,why=core.compile_module(t,f'Proof.Image_{a}',x,120); print('     compiled',a,why,o[:200] if why else '')
    for w in('callable','callable_start'):
        got,o,_=core.judge(t,'Proof.Image','Proof.Contract','g.contract','prove',[('Proof.Image_start','Proof.Image.start'),(f'Proof.Image_{w}','Proof.Image.callable')],before)
        say('the same, judged by hand with '+w,got[0][:4] if not isinstance(got,str) else ('-','-','refused',o.strip()[:100]),lambda g:g[2] in('conditional','refused'))
# limits: the any-data attempt ends at the time limit, or nothing is left for the small theorems
th=core.theorem; slow='import Lean\n#eval (IO.sleep 600000 : IO Unit)\n'
core.theorem=lambda *a:slow if 'MeetsContractAnyData' in a else th(*a)
with tmp() as d:
    t=pathlib.Path(d); row,log,_=run(t,'kiln_step',p,con(41),seconds=50); say('the any-data attempt uses all its time',short(row)+(mods(t),),lambda g:g[0]=='inconclusive' and g[2]=='time limit')
core.theorem=th; ct=core.callable_text; core.callable_text=lambda *a,**k:slow if (len(a)>4 and a[4]) else ct(*a,**k)
with tmp() as d:
    t=pathlib.Path(d); row,log,_=run(t,'kiln_step',p,con(41),seconds=60); say('the start witness uses all the time',short(row),lambda g:g[0]=='conditional' and g[3]=='time limit')
core.callable_text=ct
print('WRONG cases:',bad); sys.exit(bad>0)

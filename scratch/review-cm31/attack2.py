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
p='armv7m'
def J(t,before,a,*x):
    g,o,_=core.judge(t,'Proof.Image','Proof.Contract','g.contract',a,list(x),before)
    return tuple(g[0][:4]) if not isinstance(g,str) else ('-','-','refused',o.strip()[:120])
ST,ME,CS,CA=[(f'Proof.Image_{a}',f'Proof.Image.{b}') for a,b in(('start','start'),('meets','meets'),('callable_start','callable'),('callable','callable'))]
NO='these theorems give no label for this attempt'
with tmp() as d:
    t=pathlib.Path(d); row,log,b=run(t,'kiln_step',p,con(41)); assert row['label']=='start-data',log
    say('start, meets, start witness (control)',J(t,b,'prove',ST,ME,CS)[2:],('start-data','-'))
    say('start, meets, plain witness',J(t,b,'prove',ST,ME,CA)[2:],('conditional','no input is shown to fit beside the start data'))
    say('start, meets, no witness',J(t,b,'prove',ST,ME)[2:],('refused',NO))
    say('start, meets, start witness in an attempt to refute',J(t,b,'refute',ST,ME,CS)[2:],('refused',NO))
    say('the witness first',J(t,b,'prove',CS,ST,ME)[2:],('refused',NO))
    say('meets first, start and its witness behind',J(t,b,'prove',ME,ST,CS)[2:],('refused',NO))
with tmp() as d:
    t=pathlib.Path(d); own='def Proof.Image.startData : List CortexM.Machine.Chunk := [⟨0x20000000#32, 4, [0x29]⟩]\n'
    row,log,b=run(t,'tls_step',p,con(41,more=own).replace('import CC2Lean\n','import CC2Lean\nimport CortexM.Machine.StartData\n'))
    for a,x in(('start',core.start_text('Proof.Image','g.contract')),('callable_start',core.callable_text('Proof.Image','Proof.Contract','g.contract',None,True))):
        o,_,_,why=core.compile_module(t,f'Proof.Image_{a}',x,120); print('     compiled',a,why)
    for w in(CA,CS): say('list brought by the contract for an image without one, witness '+w[0],J(t,b,'prove',ST,ME,w),lambda g:g[2] in('conditional','refused') and 'belong' not in g[3])
with tmp() as d:
    t=pathlib.Path(d); row,log,b=run(t,'kiln_step',p,con(41,'false'))
    o,_,_,why=core.compile_module(t,'Proof.Empty','import CortexM.Prove\nimport Proof.Image\nimport Proof.Contract\nnamespace Proof.Image\nopen CortexM.Machine\ntheorem no (i : CC2Lean.In) (h : g.contract.pre i = true) : False := by\n  simp only [g.contract, g.pre] at h; split at h <;> cases h\ntheorem t : MeetsContractStartData image startData signature g.contract := fun i _ _ h => (no i h).elim\nend Proof.Image\n',120)
    print('     compiled',why,o[:300] if why else '')
    say('a theorem about no input, alone',J(t,b,'prove',('Proof.Empty','Proof.Image.t'))[2:],('refused',NO))
    for st in(False,True):
        o,_,_,why=core.compile_module(t,'Proof.Image_w',core.callable_text('Proof.Image','Proof.Contract','g.contract',None,st),60); say(f'its witness, start={st}',why,'error')
print('WRONG cases:',bad); sys.exit(bad>0)

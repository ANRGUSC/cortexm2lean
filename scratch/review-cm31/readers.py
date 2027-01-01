import sys,struct,pathlib,tempfile
R=pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0,str(R/'tools/cohort'))
import importer,check_image
H=pathlib.Path(__file__).parent
def text(raw,p):
    with tempfile.TemporaryDirectory() as t:
        f=pathlib.Path(t)/'x.elf'; f.write_bytes(raw); im=importer.Image(f,p).explore(); return im,importer.lean_module(im,im.summary(),'T')
for p in('armv6m','armv7m'):
    lists={}
    for f in sorted(H.glob(f'*-{p}.elf')):
        raw=f.read_bytes(); im,t=text(raw,p)
        reached=[(hex(r['addr']),r['size']) for r in im.summary()['ranges'] if r['writable']]
        sd=im.start_data(); i=t.index('def startData'); lists[f.stem]=t[i:]
        print(f.stem,'reached',reached,'startData',[(hex(a),n) for a,n in sd],'check',check_image.check(t,raw))
    k={lists[f'kiln_{x}-{p}'] for x in('step','none','tick','vault')}
    print(p,'one list for four entries:',len(k)==1)
p='armv7m'; raw=(H/f'kiln_step-{p}.elf').read_bytes()
shoff,=struct.unpack_from('<I',raw,32); sz,n=struct.unpack_from('<HH',raw,46); phoff,=struct.unpack_from('<I',raw,28); psz,pn=struct.unpack_from('<HH',raw,42)
S=[(shoff+sz*k,struct.unpack_from('<10I',raw,shoff+sz*k)) for k in range(n)]; W=sorted([s for s in S if s[1][2]&3==3 and s[1][5]],key=lambda s:s[1][3])
P=[(phoff+psz*k,struct.unpack_from('<8I',raw,phoff+psz*k)) for k in range(pn)]
def patch(*c):
    b=bytearray(raw)
    for a,v in c: struct.pack_into('<I',b,a,v&0xffffffff)
    return bytes(b)
data,vault,init,bss=W; dseg=P[1]
cases={'tls flag':[(vault[0]+8,0x403)],'outside segments':[(vault[0]+12,0x30000000)],'one byte past the segment':[(bss[0]+20,bss[1][5]+1)],
 'overlap by one byte':[(data[0]+20,data[1][5]+1+(vault[1][3]-data[1][3]-data[1][5]))],'same section twice':[(vault[0]+12,data[1][3]),(vault[0]+20,data[1][5])],
 'wraps':[(vault[0]+12,0xfffffff0)],'size 2^32-1':[(vault[0]+20,0xffffffff)],
 'type NULL':[(vault[0]+4,0)],'vault not writable':[(vault[0]+8,2)],'vault not allocated':[(vault[0]+8,1)],'vault execinstr too':[(vault[0]+8,7)],
 'bss typed PROGBITS':[(bss[0]+4,1)],'vault typed NOBITS':[(vault[0]+4,8)],'wrong file offset of vault in its header':[(vault[0]+16,0)],
 'bss of size 0':[(bss[0]+20,0)],'a writable header over code':[(vault[0]+12,0x08000000),(vault[0]+20,4)]}
for w,c in cases.items():
    b=patch(*c)
    try: im,t=text(b,p)
    except Exception as e: print(w,'-> import:',type(e).__name__,e); continue
    st=im.start_data(); r=check_image.check(t,b)
    vb=[]
    if not isinstance(st,str): # segment truth
        seg=raw[dseg[1][1]:dseg[1][1]+dseg[1][4]].ljust(dseg[1][5],b'\0')
        vb=all(im.read(a,k)==seg[a-dseg[1][2]:a-dseg[1][2]+k] for a,k in st)
    print(w,'->',st if isinstance(st,str) else [(hex(a),k) for a,k in st],'| reader 2:',r,'| bytes as loaded:',vb)
# wrong lists
im,t=text(raw,p); i=t.index('def startData'); head,body=t[:i],t[i:]; L=body[:body.index(']\n')+2]; items=L[L.index('[')+1:-2].split(',\n')
mk=lambda xs:t.replace(L,'def startData : List Chunk := ['+',\n'.join(xs)+']\n')
assert mk(items)==t and check_image.check(t,raw)==check_image.check(mk(items),raw)
bad={'reached only':[f'  ⟨0x20000000#32, 4, [0x29]⟩'],**{f'without {k}':items[:k]+items[k+1:] for k in range(4)},'reordered':items[::-1],'twice':items+items[:1],
 'unreached byte changed':[items[0].replace('0x8','0x9',1)]+items[1:],'vault in two halves':[items[0],'  ⟨0x2000000c#32, 4, [0x1]⟩']+items[2:],'extra element through append':None}
for w,x in bad.items():
    s=mk(x) if x else t.replace(L,L[:-1]+' ++ []\n'); assert s!=t,w; print('wrong list:',w,'->',check_image.check(s,raw))

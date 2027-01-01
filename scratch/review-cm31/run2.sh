python3 - <<'P'
import struct
raw=bytearray(open('scratch/review-cm31/kiln_step-armv7m.elf','rb').read()); so,=struct.unpack_from('<I',raw,32); sz,n=struct.unpack_from('<HH',raw,46)
for k in range(n):
    if struct.unpack_from('<I',raw,so+sz*k+12)[0]==0x2000000c: struct.pack_into('<I',raw,so+sz*k+8,0x403)
open('scratch/review-cm31/tls_step-armv7m.elf','wb').write(raw)
P
python3 scratch/review-cm31/attack2.py > "$ADHOC_OUT/attack2.txt" 2>&1

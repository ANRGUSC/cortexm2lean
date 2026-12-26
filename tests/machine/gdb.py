"""Small client for the debug port of qemu-system-arm: registers, memory, single steps."""
import atexit, os, socket, subprocess, tempfile, time

class Gdb:
    def __init__(self, machine):
        self.path = tempfile.mktemp(suffix='.gdb')
        # a vector table is all the image needs: SP 0x20003000, reset at 0x100 with a branch to itself
        self.img = tempfile.NamedTemporaryFile(suffix='.bin')
        self.img.write((0x20003000).to_bytes(4, 'little') + (0x101).to_bytes(4, 'little') + bytes(0xF8) + b'\xfe\xe7'); self.img.flush()
        self.p = subprocess.Popen(['qemu-system-arm', '-M', machine, '-S', '-display', 'none', '-monitor', 'none', '-serial', 'none',
            '-device', f'loader,file={self.img.name},addr=0,force-raw=on', '-gdb', f'unix:{self.path},server=on,wait=off'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        atexit.register(self.p.kill)
        for _ in range(200):
            if os.path.exists(self.path): break
            time.sleep(.02)
        self.s = socket.socket(socket.AF_UNIX); self.s.connect(self.path); self.s.settimeout(10); self.b = b''
        self.cmd('qSupported:xmlRegisters=arm'); self.cmd('?')
        self.xml = self.xfer('target.xml')
    def close(self): self.p.kill(); self.p.wait()
    def cmd(self, c):
        c = c.encode() if isinstance(c, str) else c
        self.s.sendall(b'$' + c + b'#%02x' % (sum(c) & 255))
        while True:
            i = self.b.find(b'$'); j = self.b.find(b'#', i)
            if i >= 0 and j >= 0 and len(self.b) >= j + 3: break
            d = self.s.recv(65536)
            if not d: raise EOFError('qemu closed the connection')
            self.b += d
        r = self.b[i + 1:j]; self.b = self.b[j + 3:]; self.s.sendall(b'+')
        return r.decode('latin1')
    def xfer(self, f):
        o, out = 0, ''
        while True:
            r = self.cmd(f'qXfer:features:read:{f}:{o:x},ffb'); out += r[1:]; o += len(r) - 1
            if r[0] == 'l': return out
    def reg(self, n): return int.from_bytes(bytes.fromhex(self.cmd(f'p{n:x}')), 'little')
    def setreg(self, n, v):
        r = self.cmd(f'P{n:x}=' + (v & 0xFFFFFFFF).to_bytes(4, 'little').hex()); assert r == 'OK', (n, r)
    def read(self, a, n):
        return bytes.fromhex(self.cmd(f'm{a:x},{n:x}'))
    def write(self, a, b):
        r = self.cmd(f'M{a:x},{len(b):x}:' + b.hex()); assert r == 'OK', (hex(a), r)
    def step(self):
        r = self.cmd('s'); assert r[0] in 'TS', r; return r

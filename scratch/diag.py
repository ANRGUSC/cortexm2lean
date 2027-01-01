"""Measurement only: run one row with CMLOG, sample memory, publish numbers and general words only."""
import os, re, subprocess as sp, sys, time, collections, bisect
row, out = sys.argv[1:3]; log = os.environ['CMLOG']
p = sp.Popen(['python3', 'bench/prove.py', row], stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
mem = []
while p.poll() is None:
    big = 0
    for q in os.listdir('/proc'):
        if q.isdigit():
            try:
                if 'lean' in open(f'/proc/{q}/comm').read(): big = max(big, int(open(f'/proc/{q}/statm').read().split()[1]) * 4 // 1024)
            except OSError: pass
    mem.append((time.monotonic() * 1000, big)); time.sleep(1)
o = open(out, 'w'); say = lambda *a: print(*a, file=o)
say([l[:120] for l in p.stdout.read().split('\n') if l.startswith(row.split('/')[0] + ' ' + row.split('/')[1])])
lines = open(log, errors='replace').read().split('\n') if os.path.exists(log) else []
kinds, pcs, t0, last = collections.Counter(), collections.Counter(), None, None
ev = []
for l in lines:
    m = re.match(r'(\d+) pc (\d+) steps (\d+)', l)
    if m: ev.append((int(m[1]), 'step')); pcs[int(m[2])] += 1; kinds['step'] += 1; continue
    m = re.match(r'(\d+) (path \d+ ends|value \d+|filled|condition|the other run (?:starts|fails|has a proof))', l)
    if m: k = re.sub(r'\d+', '', m[2]); ev.append((int(m[1]), k)); kinds[k] += 1; continue
    m = re.match(r'(omega|kernel) (\d+) ms', l)
    if m: kinds[m[1] + ' over limit'] += 1; kinds[m[1] + ' ms'] += int(m[2]); continue
    m = re.match(r'(division at \d+(?: not used: division: [a-z A-Z0-9]+|: \w+| not used)|\d+ \d+ splits in)', l)
    if m: kinds[m[1]] += 1; continue
    m = re.match(r'(open|tt|fnf|call|plan|with loop|path end)', l)
    if m: kinds[m[1]] += 1
say('events', dict(kinds)); say('most visited', pcs.most_common(12))
if ev:
    ev.sort(); ts = [e[0] for e in ev]
    for i, (t, m) in enumerate(mem):
        if i % 3 == 0:
            a, b = bisect.bisect_left(ts, t - 3000), bisect.bisect_left(ts, t)
            say(f'{(t - mem[0][0]) / 1000:.0f} s {m} MB', dict(collections.Counter(e[1] for e in ev[a:b])))
    g = [(ev[i + 1][0] - ev[i][0], ev[i][1]) for i in range(len(ev) - 1)]
    say('longest gaps', sorted(g, reverse=True)[:12])

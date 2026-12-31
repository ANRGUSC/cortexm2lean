"""Seconds of each clock: with and without the clocks inside it, for each thread. Names of prover functions and numbers only."""
import sys, collections, statistics
L = open(sys.argv[1]).read().split('\n')
st = collections.defaultdict(list); inc = collections.Counter(); own = collections.Counter(); num = collections.Counter(); leaves = collections.Counter(); one = collections.defaultdict(list)
first = last = None
for l in L:
    if l.startswith('done'): print(sys.argv[2], 'steps splits omegas', l[5:]); continue
    p = l.split('|')
    if len(p) != 4 or p[3] not in ('0', '1'): continue
    tid, n, t = p[0], p[1], int(p[2]); first = first or t; last = t; s = st[tid]
    if p[3] == '1': s.append([n, t, 0]); continue
    if not s: continue
    n0, t0, inner = s.pop(); d = t - t0
    top = s[0][0] if s else n
    zone = 'leaf' if n == 'leaf' or any(x[0] == 'leaf' for x in s) else 'path'
    own[zone, n] += d - inner; num[zone, n] += 1
    if not any(x[0] == n for x in s): inc[zone, n] += d; one[n].append(d)
    if s: s[-1][2] += d
print(sys.argv[2], 'seconds from first to last event', round((last - first) / 1e9, 1), 'threads', len(st))
for k, v in sorted(own.items(), key=lambda x: -x[1])[:32]: print(f'{sys.argv[2]} {k[0]:5} {k[1]:14} own {v/1e9:7.1f} s  with inner {inc[k]/1e9:7.1f} s  times {num[k]}')
v = sorted(one['leaf'], reverse=True)
if v: print(sys.argv[2], 'leaves', len(v), 'seconds largest', [round(x / 1e9, 1) for x in v[:12]], 'median', round(statistics.median(v) / 1e9, 2))
for tid, s in st.items():
    if s: print(sys.argv[2], 'not finished in a thread:', [x[0] for x in s][-6:])

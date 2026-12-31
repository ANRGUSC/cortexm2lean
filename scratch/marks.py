"""When the run with loop summaries starts and when the last event is. Numbers only."""
import re, sys
t0 = last = None; mark = []; n = 0; pend = False
for l in open(sys.argv[1], errors='replace'):
    if l.startswith('with loop summaries'): pend = True
    m = re.match(r'(\d{5,}) (pc|value|path \d+ ends|the other run \w+)', l)
    if not m: continue
    t = int(m[1]); t0 = t0 or t
    if pend: mark.append((round(((last or t) - t0) / 1000, 1), round((t - t0) / 1000, 1), n)); pend = False
    n += m[2] == 'pc'; last = t
print('   second run (last event before, first after, steps so far)', mark, 'last event', round((last - t0) / 1000, 1), 'steps', n)

#!/usr/bin/env python3
"""Writes tables.h: constant tables that are too long for a proof case by case.

    python3 examples/functions/src/tables.py > examples/functions/src/tables.h

gauge_curve: volume for each of 5000 float heights of a tank gauge, a parabola.
seat_zone: price zone of each of 5888 seats of a theatre (92 rows of 64), by balcony (16 rows each) and by middle or side place.
zone_price: price of each of the 12 zones.
bellows: a short table for an index that is a product, also for functions that need no such rule.
cranes, jib_reach: 600 records of a crane yard, of which one small field picks the reach of the jib; the fields beside it are large.
latch_code: a short table of 64 entries, for a function that needs no rule for long tables."""


def rows(name, ctype, values, per=24):
    out = [f'static const {ctype} {name}[{len(values)}] __attribute__((section(".rodata.{name}"))) = {{']
    out += ['    ' + ', '.join(map(str, values[i:i + per])) + ',' for i in range(0, len(values), per)]
    return '\n'.join(out) + '\n};'


print('/* written by tables.py, do not edit */')
print(rows('gauge_curve', 'uint16_t', [h * h // 512 + 3 for h in range(5000)]))
print(rows('seat_zone', 'uint8_t', [2 * (s // 1024) + (0 if 16 <= s % 64 < 48 else 1) for s in range(5888)]))
print(rows('zone_price', 'uint16_t', [105 - 12 * (z // 2) - 15 * (z % 2) for z in range(12)]))
print(rows('bellows', 'uint8_t', [i // 8 + 1 for i in range(80)]))
print('typedef struct { uint16_t serial; int16_t jib; uint32_t hours; } crane;')
print('static const crane cranes[600] = {')
for i in range(0, 600, 8):
    print('    ' + ' '.join(f'{{{40000 + 37 * k % 25000}, {(k ^ k // 8) % 8}, {1000003 * (k + 1) % 4294967296}u}},' for k in range(i, min(i + 8, 600))))
print('};')
print(rows('jib_reach', 'uint16_t', [300 + 25 * j for j in range(8)]))
print(rows('latch_code', 'uint8_t', [(k * 5 + 1) % 16 for k in range(64)]))

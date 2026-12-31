#!/usr/bin/env python3
"""Writes tables.h: constant tables that are too long for a proof case by case.

    python3 examples/functions/src/tables.py > examples/functions/src/tables.h

gauge_curve: volume for each of 5000 float heights of a tank gauge, a parabola.
seat_zone: price zone of each of 5888 seats of a theatre (92 rows of 64), by balcony (16 rows each) and by middle or side place.
zone_price: price of each of the 12 zones.
bellows: a short table for an index that is a product, also for functions that need no such rule.
cranes, jib_reach: 600 records of a crane yard, of which one small field picks the reach of the jib; the fields beside it are large.
tide_mark_tab: the mark of the tide for 2048 minutes, short enough to need no rule for long tables; TIDE is where the mark changes.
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
TIDE = [(6, 7), (12, 3), (16, 2), (20, 7), (22, 3), (30, 5), (40, 2), (44, 5), (56, 6), (66, 1), (72, 7), (80, 2), (84, 5), (92, 2), (98, 3), (100, 1), (110, 7), (116, 5), (124, 2), (128, 1), (130, 7), (134, 6), (144, 4), (154, 6), (164, 1), (166, 7), (178, 6), (182, 3), (184, 1), (194, 4), (196, 7), (206, 1), (212, 4), (224, 7), (234, 1), (240, 5), (242, 7), (250, 5), (260, 2), (264, 5), (272, 4), (284, 2), (292, 1), (294, 4), (306, 1), (318, 3), (326, 1), (332, 5), (342, 6), (350, 1), (362, 4), (374, 6), (376, 2), (382, 5), (384, 1), (392, 3), (400, 5), (402, 1), (410, 2), (412, 6), (414, 2), (416, 6), (424, 1), (432, 4), (434, 7), (438, 2), (444, 7), (446, 2), (450, 1), (452, 7), (456, 6), (466, 7), (474, 5), (486, 6), (496, 4), (504, 5), (510, 7), (512, 4), (522, 3), (532, 4), (536, 1), (546, 4), (548, 1), (550, 6), (554, 1), (556, 6), (558, 5), (562, 6), (564, 7), (572, 2), (574, 6), (582, 3), (590, 4), (600, 6), (608, 2), (620, 4), (626, 3), (628, 7), (638, 3), (644, 2), (650, 3), (662, 6), (670, 7), (682, 5), (690, 4), (696, 6), (706, 7), (718, 6), (724, 1), (730, 6), (732, 2), (736, 3), (748, 1), (752, 7), (762, 5), (772, 6), (782, 1), (792, 7), (804, 5), (806, 6), (818, 7), (822, 3), (826, 6), (832, 1), (844, 5), (856, 4), (858, 6), (864, 1), (870, 4), (882, 5), (894, 7), (896, 1), (904, 6), (908, 4), (916, 7), (926, 1), (934, 4), (938, 1), (950, 7), (956, 5), (962, 6), (966, 5), (978, 1), (980, 5), (992, 4), (1002, 6), (1004, 2), (1016, 4), (1020, 5), (1030, 7), (1042, 3), (1048, 4), (1052, 2), (1060, 5), (1068, 4), (1080, 6), (1090, 7), (1094, 4), (1106, 1), (1110, 7), (1120, 6), (1132, 3), (1144, 6), (1150, 3), (1162, 4), (1166, 5), (1176, 3), (1188, 2), (1194, 3), (1198, 2), (1204, 6), (1208, 7), (1214, 5), (1222, 3), (1228, 4), (1232, 6), (1234, 4), (1244, 6), (1246, 3), (1252, 2), (1254, 3), (1264, 4), (1272, 5), (1282, 4), (1294, 7), (1296, 6), (1304, 7), (1314, 3), (1322, 4), (1330, 2), (1338, 4), (1348, 5), (1354, 1), (1364, 3), (1370, 4), (1380, 7), (1388, 6), (1398, 1), (1408, 4), (1414, 3), (1426, 5), (1428, 3), (1434, 2), (1436, 4), (1448, 2), (1452, 1), (1460, 5), (1466, 3), (1472, 1), (1484, 3), (1488, 2), (1494, 4), (1506, 1), (1514, 5), (1516, 6), (1524, 2), (1528, 6), (1540, 5), (1542, 4), (1544, 5), (1552, 1), (1554, 6), (1560, 4), (1568, 3), (1576, 5), (1578, 7), (1582, 5), (1588, 2), (1598, 7), (1610, 1), (1622, 6), (1632, 2), (1636, 7), (1646, 2), (1652, 3), (1658, 1), (1670, 5), (1680, 1), (1690, 2), (1696, 6), (1704, 4), (1708, 1), (1718, 4), (1726, 6), (1734, 4), (1744, 1), (1750, 2), (1752, 6), (1760, 2), (1766, 7), (1776, 3), (1788, 4), (1794, 6), (1800, 2), (1802, 1), (1804, 5), (1808, 7), (1818, 1), (1826, 7), (1828, 2), (1840, 6), (1852, 4), (1856, 5), (1864, 6), (1868, 3), (1874, 2), (1876, 6), (1882, 4), (1892, 5), (1900, 2)]
print(rows('tide_mark_tab', 'uint8_t', [([0] + [v for s, v in TIDE if s <= i])[-1] for i in range(2048)]))
print(rows('latch_code', 'uint8_t', [(k * 5 + 1) % 16 for k in range(64)]))

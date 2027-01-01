/* Loops that multiply when they are unrolled, for the late run (docs/proofs.md, step 14), and controls with about as many paths that are proved
   path by path. From a set that an agent wrote from a description of the shapes alone; here the marks behind the data have an array of their own. */
#include <stdint.h>
#define ONE_ROUND _Pragma("clang loop unroll(disable)")

/* Elevator: order = 8 * stops + service mode. The mode stays in the low bits of a byte of the log while the stops are written down. */
uint32_t lift_trip(const uint8_t *floors, uint32_t stops, uint32_t hour, uint8_t *log) {
    uint32_t i, key = hour < 6u ? 1u : hour < 9u ? 2u : hour < 17u ? 4u : hour < 20u ? 8u : 16u;
    log[0] = (uint8_t)(stops << 3);
    ONE_ROUND for (i = 0; i < stops; i++) log[1u + i] = (uint8_t)(floors[i] ^ key);
    switch (log[0] & 7u) {
    case 0: return stops;
    case 1: return 2u * stops + 3u;
    case 2: log[1] = (uint8_t)key; return 0;
    case 3: log[0] = 1; return key;
    case 4: return key >> 3;
    default: return 0xFFFFFFFFu;
    }
}
/* Irrigation: the settings of n valves go to both halves of a sheet, the second time with the mark of the water source. */
uint32_t water_plan(const uint8_t *valve, uint32_t n, uint32_t source, uint8_t *sheet) {
    uint32_t mark, i;
    if (source < 10u) mark = 1; else if (source < 100u) mark = 2; else mark = 4;
    ONE_ROUND for (i = 0; i < n; i++) sheet[i] = valve[i];
    ONE_ROUND for (i = 0; i < n; i++) sheet[32u + i] = (uint8_t)(valve[i] ^ mark);
    return mark;
}
/* Water meter: the first of 32 readings below the limit, or 32; on a day off 100 more. No count is unknown: 2 * 33 = 66 paths. */
uint32_t first_low(const uint8_t *reading, uint32_t limit, uint32_t off) {
    uint32_t add = off ? 100u : 0u, i;
    if (off) { for (i = 0; i < 32u; i++) if (reading[i] < limit) return 100u + i; return 132; }
    for (i = 0; i < 32u; i++) if (reading[i] < limit) return i;
    return add + 32u;
}

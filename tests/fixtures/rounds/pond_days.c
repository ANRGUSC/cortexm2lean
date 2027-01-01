#include <stdint.h>

/* Garden pond, in microlitres: each day an eighth is lost and rain is added;
   count the days in *days until the level is below 5000 litres. */
uint64_t pond_days(uint64_t level, uint32_t rain, uint32_t *days)
{
    while (level >= 5000000000ull) {
        level = level - (level >> 3) + rain;
        *days += 1u;
    }
    return level;
}

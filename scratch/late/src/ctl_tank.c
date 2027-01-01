#include <stdint.h>

/* Water tank: on rainy days some water is added and both levels are logged;
   then the daily use is drawn for at most 34 days. Result: full days served. */
uint32_t ctl_tank(uint32_t level, uint32_t use, uint32_t rain, uint32_t *log)
{
    if (rain != 0u) {
        log[0] = level;
        level += rain * 3u + 1u;
        log[1] = level;
        log[2] = rain;
    }
    for (uint32_t day = 0; day < 34u; day++) {
        if (level < use)
            return day;
        level -= use;
    }
    return 34;
}

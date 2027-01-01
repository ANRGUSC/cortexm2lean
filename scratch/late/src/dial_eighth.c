#include <stdint.h>

/* Bench instrument: low three bits = position of the dial in eighths of a
   turn; higher bits = number of the first failed check (0: none). */
uint32_t dial_eighth(uint32_t clicks, uint32_t power, uint32_t gain,
                     uint32_t range, uint32_t probe, uint32_t warm)
{
    uint32_t pos = clicks & 7u;
    if (power < 9u)    return 8u + pos;
    if (gain > 20u)    return 16u + pos;
    if (range == 3u)   return 24u + pos;
    if (probe >= 100u) return 32u + pos;
    if (warm == 0u)    return 40u + pos;
    return pos;
}

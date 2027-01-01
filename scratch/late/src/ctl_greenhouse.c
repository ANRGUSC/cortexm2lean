#include <stdint.h>

/* Greenhouse: six independent switches, each logging two values when on, then
   a counting loop of 16 rounds that mixes the sum. */
uint32_t ctl_greenhouse(uint32_t sw, uint32_t heat, uint32_t *log)
{
    uint32_t sum = heat;
    if (sw & 1u)  { log[0] = sum; sum = sum * 3u + 1u;  log[1] = sum; }
    if (sw & 2u)  { log[2] = sum; sum = sum * 5u + 2u;  log[3] = sum; }
    if (sw & 4u)  { log[4] = sum; sum = sum * 7u + 3u;  log[5] = sum; }
    if (sw & 8u)  { log[6] = sum; sum = sum * 9u + 4u;  log[7] = sum; }
    if (sw & 16u) { log[8] = sum; sum = sum * 11u + 5u; log[9] = sum; }
    if (sw & 32u) { log[10] = sum; sum = sum * 13u + 6u; log[11] = sum; }
    for (uint32_t i = 0; i < 16u; i++)
        sum = (sum ^ (sum >> 3)) + i;
    return sum;
}

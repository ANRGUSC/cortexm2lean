#include <stdint.h>

/* Train ticket: serial, fare and zone, high byte first, then 12 punch marks. */
uint32_t ticket_record(uint8_t *rec, uint32_t len, uint32_t serial,
                       uint32_t fare, uint32_t zone)
{
    if (len < 20u) return 0;
    rec[0] = (uint8_t)(serial >> 24);
    rec[1] = (uint8_t)(serial >> 16);
    rec[2] = (uint8_t)(serial >> 8);
    rec[3] = (uint8_t)serial;
    rec[4] = (uint8_t)(fare >> 8);
    rec[5] = (uint8_t)fare;
    rec[6] = (uint8_t)(zone >> 8);
    rec[7] = (uint8_t)zone;
    for (uint32_t i = 0; i < 12u; i++)
        rec[8u + i] = (uint8_t)(zone + 7u * i);
    return 20;
}

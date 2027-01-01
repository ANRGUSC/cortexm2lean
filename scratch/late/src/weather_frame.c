#include <stdint.h>

/* Weather station: pressure, wind and rain, low byte first, then a test
   pattern up to the end of the frame. */
void weather_frame(uint8_t *out, uint32_t len, uint32_t pressure,
                   uint32_t wind, uint32_t rain)
{
    out[0] = (uint8_t)pressure;
    out[1] = (uint8_t)(pressure >> 8);
    out[2] = (uint8_t)(pressure >> 16);
    out[3] = (uint8_t)(pressure >> 24);
    out[4] = (uint8_t)wind;
    out[5] = (uint8_t)(wind >> 8);
    out[6] = (uint8_t)rain;
    out[7] = (uint8_t)(rain >> 8);
    for (uint32_t i = 8; i < len; i++)
        out[i] = (uint8_t)(5u * i + 1u);
}

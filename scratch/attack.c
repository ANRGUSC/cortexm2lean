/* Attack functions of review-cm22, written from scratch. Not for merging. */
#include <stdint.h>
#define W(p) ((p)[0] | (uint32_t)(p)[1] << 8 | (uint32_t)(p)[2] << 16 | (uint32_t)(p)[3] << 24)
static void put(uint8_t *o, uint32_t v) { for (int i = 0; i < 4; i++) o[i] = (uint8_t)(v >> 8 * i); }
/* 7 * 65536 + 20001 = 478753 */
#define MULADD(CARRY1, CARRY2) \
  uint32_t s = W(in), a = W(in + 4), lo = s & 0xffff, hi = s >> 16; \
  uint32_t mid = lo * 7 + hi * 20001; \
  uint32_t low = lo * 20001 + (mid << 16); \
  uint32_t high = hi * 7 + (mid >> 16) + (CARRY1); \
  uint32_t r = low + a; high += (CARRY2); put(out, r); put(out + 4, high);
void ma_ok(uint8_t *out, const uint8_t *in) { MULADD(low < mid << 16, r < a) }
void ma_nocarry(uint8_t *out, const uint8_t *in) { MULADD(low < mid << 16, 0) }
void ma_lecarry(uint8_t *out, const uint8_t *in) { MULADD(low < mid << 16, r <= a) }
void ma_edge(uint8_t *out, const uint8_t *in) { MULADD(low < mid << 16, r < a) }
/* two 32-bit numbers in bytes, added byte by byte with carries, five bytes out */
#define ADDB uint32_t c = 0; for (int i = 0; i < 4; i++) { c += in[i] + (uint32_t)in[4 + i]; out[i] = (uint8_t)c; c >>= 8; } out[4] = (uint8_t)c;
void sum_ok(uint8_t *out, const uint8_t *in) { ADDB }
void sum_byte3(uint8_t *out, const uint8_t *in) { ADDB }
/* rounds up a 16-bit number to units of 65535: 0 stays 0 */
void unit_ok(uint8_t *out, const uint8_t *in) { uint32_t x = in[0] | (uint32_t)in[1] << 8; put(out, (x + 65534) / 65535); }
void unit_edge(uint8_t *out, const uint8_t *in) { uint32_t x = in[0] | (uint32_t)in[1] << 8; put(out, (x + 65534) / 65535); }

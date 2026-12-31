/* Small functions of our own, compiled with clang -Os. SPDX: same licence as the repository. */
#include <stdint.h>
uint32_t clamp_u32(uint32_t x, uint32_t lo, uint32_t hi) { return x < lo ? lo : x > hi ? hi : x; }
uint32_t is_digit(uint8_t c) { return c >= '0' && c <= '9'; }
uint32_t abs_diff(uint32_t a, uint32_t b) { return a > b ? a - b : b - a; }
uint64_t add64(uint64_t a, uint64_t b) { return a + b; }
uint32_t load_be16(const uint8_t *p) { return (uint32_t)p[0] << 8 | p[1]; }
void store_le32(uint8_t *p, uint32_t v) { for (int i = 0; i < 4; i++) p[i] = (uint8_t)(v >> 8 * i); }
void clear16(uint8_t *p) { for (int i = 0; i < 16; i++) p[i] = 0; }
uint32_t sum8(const uint8_t *p) { uint32_t s = 0; for (int i = 0; i < 8; i++) s += p[i]; return s; }
/* The low word of an exclusive or of a 64-bit value, which comes in two registers, with two words. */
uint32_t xor_low(uint64_t a, uint32_t b, uint32_t c) { return (uint32_t)(a ^ b ^ c); }
/* Sets the byte to 1 and returns what it was. ARMv7-M only: LDREXB and STREXB. */
#if defined(__ARM_ARCH) && __ARM_ARCH >= 7
uint32_t flag_swap(uint8_t *p) { return __atomic_exchange_n(p, 1, __ATOMIC_SEQ_CST); }
#endif
/* An exclusive or of three words, at least 2. The contract names the operands in another order than the code. */
uint32_t xor3_floor(uint32_t a, uint32_t b, uint32_t c) { uint32_t x = a ^ b ^ c; return x < 2 ? 2 : x; }
/* Bit 8 of an or of two sums, returned as a 16-bit value. The code does not extend it: it is 0 or 1. */
int16_t high_flag(uint32_t x, uint32_t y) { return (int16_t)(((x + 0xFFC6u) | (y + 0xFFD3u)) >> 8) & 1; }
/* Loops over buffers of any length: the number of iterations is an argument. */
void fill_from(uint8_t *p, uint32_t n, uint32_t k, uint8_t v) { while (k < n) p[k++] = v; }
void invert_into(const uint8_t *from, uint8_t *to, uint32_t n) { for (uint32_t i = 0; i != n; i++) to[i] = 255 - from[i]; }
void flip_bytes(uint8_t *p, uint32_t n, uint8_t k) { for (uint32_t i = 0; i < n; i++) p[i] ^= k; }

#include <stdint.h>
/* own attacks for the review of pull request 26 */
void two_fills(uint8_t *a, uint32_t n, uint8_t *b, uint32_t m, uint8_t v) {
  for (uint32_t i = 0; i < n; i++) a[i] = v;
  for (uint32_t j = 0; j < m; j++) b[j] = (uint8_t)~v; }
void copy_then_mix(const uint8_t *s, uint32_t n, uint8_t *t, uint8_t *k, uint32_t m) {
  for (uint32_t i = 0; i < n; i++) t[i] = s[i];
  for (uint32_t j = 0; j < m; j++) k[j] = k[j] ^ 0x5a; }
__attribute__((noinline)) static void lay(uint8_t *p, uint32_t n, uint8_t v) { for (uint32_t i = 0; i < n; i++) p[i] = v; }
void lay_twice(uint8_t *a, uint32_t n, uint8_t *b, uint32_t m) { lay(a, n, 3); lay(b, m, 4); }
void word_rows(uint32_t *a, uint32_t n, uint32_t *b, uint32_t m, uint32_t v) {
  for (uint32_t i = 0; i < n; i++) a[i] = v;
  for (uint32_t j = 0; j < m; j++) b[j] = v + 1; }

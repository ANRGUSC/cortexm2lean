#include <stdint.h>
/* own attacks for the review of pull request 19 */
void push_up(uint8_t *b, uint32_t n, uint32_t d) { for (uint32_t i = 0; i < n; i++) b[d + i] = b[i]; }
void regrow(const uint8_t *was, uint32_t m, uint8_t *now, uint32_t n) { (void)m; for (uint32_t i = 0; i < n; i++) now[i] = was[i]; }
void until_zero(const uint8_t *s, uint8_t *d) { uint32_t i = 0; while (s[i]) { d[i] = s[i]; i++; } }
void eats_itself(uint8_t *p) { uint32_t i = 0; while (p[0] != 7) { p[i] = 7; i++; } }
uint32_t stuck(const uint8_t *s) { uint32_t i = 0; while (s[i]) { if (s[i] != 9) i++; } return i; }
uint32_t first_zero(const uint8_t *s) { uint32_t i = 0; while (s[i]) i++; return i; }
void forty(uint8_t *p, uint8_t v) { for (uint32_t i = 0; i < 40; i++) p[i] = v; }

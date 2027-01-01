#include <stdint.h>

/* Recipe: left[i] = grams still to be added after ingredient i. The first loop
   stores running sums; the second walks back from where the first stopped. */
uint32_t recipe_left(const uint16_t *grams, uint32_t *left, uint32_t n)
{
    uint32_t total = 0, i;
    for (i = 0; i < n; i++) {
        total += grams[i];
        left[i] = total;
    }
    while (i > 0) {
        i--;
        left[i] = total - left[i];
    }
    return total;
}

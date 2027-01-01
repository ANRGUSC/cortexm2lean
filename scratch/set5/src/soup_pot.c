/* Soup: order = 4 * bowls + bread kind; each bowl is seasoned by taste. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int soup_pot(unsigned int order, unsigned int taste,
                      const unsigned char *broth, unsigned char *bowl)
{
    unsigned int bowls = order >> 2, pinch, bread, i;

    if (taste == 0)
        pinch = 6;                  /* mild */
    else if (taste < 25u)
        pinch = 71;                 /* savoury */
    else if (taste < 200u)
        pinch = 158;                /* hot */
    else
        pinch = 229;                /* fiery */
    ONE_ROUND
    for (i = 0; i < bowls; i++)
        bowl[i] = (unsigned char)(broth[i] + pinch);
    bread = order & 3u;
    if (bread >= 2u) {
        if (bread == 3u)
            return 57;
        return 103;
    }
    if (bread == 0)
        return 18;
    return 244;
}

/* Beads: cord = 4 * beads + knot kind; the knot also shifts every colour. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

static __attribute__((noinline)) unsigned int bead_knot(unsigned int cord)
{
    return cord & 3u;
}

unsigned int bead_cord(unsigned int cord, unsigned int oven,
                       unsigned int tint, unsigned char *bead)
{
    unsigned int beads = cord >> 2, glaze, knot, i;

    if (oven < 90u)
        glaze = 0x2E;               /* matt */
    else if (oven < 160u)
        glaze = 0xD3;               /* satin */
    else
        glaze = 0x68;               /* gloss */
    ONE_ROUND
    for (i = 0; i < beads; i++)
        bead[i] = (unsigned char)(((tint + i) ^ glaze) + (cord & 3u));
    knot = bead_knot(cord);
    if (knot == 0)
        return 191;
    if (knot == 2u)
        return 250;
    return 22;
}

/* Sledding: bits 8..15 of pass are the gates, the low byte is the sled. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

static __attribute__((noinline)) unsigned int sled_class(unsigned int pass)
{
    unsigned int sled = pass & 255u;

    if (sled < 40u)
        return 11;
    if (sled == 200u)
        return 185;
    return 76;
}

unsigned int sled_run(unsigned int pass, unsigned int frost,
                      const unsigned char *flag, unsigned char *gate)
{
    unsigned int gates = (pass >> 8) & 255u, paint, wax, i;

    if (frost < 3u) {               /* slush */
        paint = 0xE1;
        wax = 150;
    } else if (frost < 31u) {       /* packed snow */
        paint = 0x4C;
        wax = 29;
    } else {                        /* ice */
        paint = 0x97;
        wax = 242;
    }
    ONE_ROUND
    for (i = 0; i < gates; i++)
        gate[i] = (unsigned char)(flag[i] ^ paint);
    return sled_class(pass) + wax;
}

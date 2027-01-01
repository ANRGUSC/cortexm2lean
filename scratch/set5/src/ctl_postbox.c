/* Post office: first pigeonhole that holds the stamp, if the desk is open. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int ctl_postbox(const unsigned char *hole, unsigned int stamp,
                         unsigned int minute, unsigned int parcel)
{
    unsigned int desk = 171, fee = 88, i;

    if (minute >= 1000u) {          /* closed */
        if (parcel == 0)
            return 61;
        return 147;
    }
    if (minute < 30u)
        desk = 23;
    if (parcel == 0)
        fee = 5;
    ONE_ROUND
    for (i = 0; i < 16u; i++)
        if (hole[i] == stamp)
            break;
    return desk + (fee ^ i);
}

#include <stdint.h>

/* Control: put 5-cent coins in a meter until the price is covered. */
uint32_t ctl_coins(uint32_t paid, uint32_t price)
{
    while (paid < price)
        paid += 5u;
    return paid;
}

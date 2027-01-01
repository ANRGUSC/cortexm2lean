/* Reviewer's own images: what a function reaches and what the image defines differ in every writable section. */
#define IN(s) __attribute__((section(s)))
unsigned setpoint = 41;            /* read, then changed by kiln_step */
unsigned spare[2] = {7, 8};        /* same section, no code names it */
unsigned char trace_[1500];        /* .bss, no code names it */
unsigned ticks;                    /* .bss */
IN(".vault") unsigned vault[300] = {1, 2, 3, [299] = 77};   /* a section of its own, longer than one block */
IN(".init_array") unsigned first[1] = {0x1234};
#ifdef PARK
IN(".park") unsigned park[2048];            /* lies where the search for a witness puts the stack */
#endif
unsigned kiln_step(unsigned x) { unsigned r = x + setpoint; setpoint = 0; return r; }
unsigned kiln_none(unsigned x) { return x + 3; }
unsigned kiln_tick(unsigned x) { *(volatile unsigned *)&ticks = x; return *(volatile unsigned *)&ticks; }
unsigned kiln_vault(unsigned x) { unsigned r = x + vault[299]; vault[299] = 5; return r; }

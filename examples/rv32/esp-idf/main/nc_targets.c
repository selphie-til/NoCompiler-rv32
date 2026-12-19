#include "nc_targets.h"

#include "esp_attr.h"

/* noinline keeps each function as its own symbol; used keeps the compiler from
 * dropping it. The volatile function pointers in main.c keep the linker from
 * garbage-collecting the sections. */
#define NC_TARGET __attribute__((noinline, used))

NC_TARGET int32_t nc_sum(const int32_t *p, uint32_t n)
{
    int32_t acc = 0;
    for (uint32_t i = 0; i < n; i++) {
        /* Unsigned add so overflow wraps instead of being undefined. */
        acc = (int32_t)((uint32_t)acc + (uint32_t)p[i]);
    }
    return acc;
}

NC_TARGET int32_t nc_qmul(int32_t a, int32_t b)
{
    /* The 64-bit value is internal only. The signature stays 32-bit. */
    return (int32_t)(((int64_t)a * (int64_t)b) >> 16);
}

/* IRAM_ATTR comes from esp_attr.h and places the function in .iram1, which the
 * linker script (ld.iram.sections, ldgen) puts in .iram0.text. */
NC_TARGET IRAM_ATTR int nc_pixel_index(int x, int y)
{
    if ((unsigned)x >= 5u || (unsigned)y >= 5u) {
        return -1;
    }
    return y * 5 + x;
}

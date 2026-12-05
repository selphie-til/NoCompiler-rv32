#include <stdint.h>

#include "nc_targets.h"

/* Calls go through volatile pointers so the compiler cannot inline or fold them
 * and the linker keeps the functions (the build uses --gc-sections). */
static int32_t (*volatile sum_fn)(const int32_t *, uint32_t) = nc_sum;
static int32_t (*volatile qmul_fn)(int32_t, int32_t) = nc_qmul;
static int (*volatile pixel_fn)(int, int) = nc_pixel_index;

/* Written so the results stay observable. */
volatile int32_t nc_sink;

void app_main(void)
{
    static const int32_t data[4] = {1, -2, 3, 0x7fffffff};
    nc_sink = sum_fn(data, 4);
    nc_sink = qmul_fn(0x00018000, 0x00028000); /* 1.5 * 2.5 in Q16 */
    nc_sink = pixel_fn(2, 3);
    nc_sink = pixel_fn(5, 0);
}

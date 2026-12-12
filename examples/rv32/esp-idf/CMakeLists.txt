# Boilerplate order follows ESP-IDF v6.1.1 examples/get-started/hello_world/CMakeLists.txt.
cmake_minimum_required(VERSION 3.22)

include($ENV{IDF_PATH}/tools/cmake/project.cmake)
# Build only `main` and the common components it needs. MINIMAL_BUILD is a documented
# build property (docs/en/api-guides/build-system.rst, "MINIMAL_BUILD").
idf_build_set_property(MINIMAL_BUILD ON)
project(nocompiler_fixture)

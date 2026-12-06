#!/usr/bin/env python3
"""Run the generated short-state hash at the boundary of a protected page."""

import argparse
from pathlib import Path
import resource
import subprocess
from tempfile import TemporaryDirectory


HARNESS = r"""
#include <cstddef>
#include <cstring>
#include <sys/mman.h>
#include <unistd.h>

#define mix(a,b,c) do {} while(0)
using byte = char;
struct AbstractActor {
    int stateSize;
    int hashmapSize;
    unsigned int hashCode(byte* v);
};

{hash_code}

int main() {
    const long pageSize = sysconf(_SC_PAGESIZE);
    if (pageSize <= 0) return 2;
    void* memory = mmap(nullptr, 2 * pageSize, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (memory == MAP_FAILED) return 3;
    auto* boundary = static_cast<byte*>(memory) + pageSize;
    if (mprotect(boundary, pageSize, PROT_NONE) != 0) return 4;
    for (int length = 1; length < 8; ++length) {
        AbstractActor actor{length, 4};
        char* state = boundary - length;
        memset(state, 1, length);
        volatile unsigned int bucket = actor.hashCode(state);
        (void)bucket;
    }
    return munmap(memory, 2 * pageSize) != 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parents[1] / "src/main/resources/vtl/common/StorableActorPatchTemplate.vm"
    parser.add_argument("--template", type=Path, default=default)
    options = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    source = options.template.read_text()
    start = source.index("unsigned int AbstractActor::hashCode")
    end = source.index("long AbstractActor::marshalActor()", start)
    with TemporaryDirectory() as output:
        root = Path(output)
        probe = root / "probe.cpp"
        probe.write_text(HARNESS.replace("{hash_code}", source[start:end]))
        binary = root / "probe"
        subprocess.run(["c++", "-std=c++11", "-O0", probe, "-o", binary], check=True)
        subprocess.run([binary], check=True)
    print("Short-state hash stayed inside every buffer of length 1 through 7")


if __name__ == "__main__":
    main()

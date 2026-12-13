# Sum-free sets and the size of the continuum

Entry point: [`Erdos949.lean`](Erdos949.lean).

Both relative consistency statements for Erdős Problem 949 over ZFC, including the construction of a symmetric counterexample.

Run from this directory on Linux with elan and Python 3.10 or later. The toolchain and mathlib revision are pinned. Allow ample memory for parallel compilation.

```bash
lake update
lake exe cache get
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH" && python3 build.py > rebuild.log && python3 replay.py > recheck.log'
```

The regular case uses [Dominik-O22](https://github.com/Dominik-O22/erdos949-regular). The forcing library is adapted from [Chucheng Xiang](https://github.com/xccElephant/zfc-forcing-lean). See the bundled licences.

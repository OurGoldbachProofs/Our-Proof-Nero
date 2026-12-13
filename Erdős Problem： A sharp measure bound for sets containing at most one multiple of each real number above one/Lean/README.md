# A sharp measure bound for sets containing at most one multiple of each real number above one

Entry point: [`MultExact.lean`](MultExact.lean).

The sharp measure bounds for every cutoff, stability and uniqueness up to null sets.

Run from this directory on Linux with elan and Python 3.10 or later. The toolchain and mathlib revision are pinned. Allow ample memory for parallel compilation.

```bash
lake update
lake exe cache get
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH" && python3 audit.py MultExact > rebuild.log'
```


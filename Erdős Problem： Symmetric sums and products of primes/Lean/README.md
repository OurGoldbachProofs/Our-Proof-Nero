# Symmetric sums and products of primes

Entry point: [`SymPaper.lean`](SymPaper.lean).

The density and sign-change theorems for symmetric sums and products of primes.

Run from this directory on Linux with elan and Python 3.10 or later. The toolchain and mathlib revision are pinned. Allow ample memory for parallel compilation.

```bash
lake update
lake exe cache get
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH" && python3 audit.py SymPaper > rebuild.log'
```


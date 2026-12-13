# The minimum integral of the Lebesgue function

Entry point: [`LebPaper.lean`](LebPaper.lean).

The additive estimate for the minimum integral and the resulting constant term.

Run from this directory on Linux with elan and Python 3.10 or later. The toolchain and mathlib revision are pinned. Allow ample memory for parallel compilation.

```bash
lake update
lake exe cache get
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH" && python3 audit.py LebPaper > rebuild.log'
```


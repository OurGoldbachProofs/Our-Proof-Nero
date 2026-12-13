# The order of consecutive prime gaps

Entry point: [`GapsMain.lean`](GapsMain.lean).

The results on fixed gap vectors, positive lower density and the number of recurring orders, together with the comparisons in the appendix.

Run from this directory on Linux with elan and Python 3.10 or later. The toolchain and mathlib revision are pinned. Allow ample memory for parallel compilation.

```bash
lake update
lake exe cache get
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH" && python3 audit.py GapsMain > rebuild.log'
```

The formal proof uses orthogonal sieve weights in Sections 2 and 4. See [PORTS.md](PORTS.md) and the bundled licences for the Bombieri–Vinogradov library and its dependencies.

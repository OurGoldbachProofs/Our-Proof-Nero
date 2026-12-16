# Q473Plus · Lean sources

[Paper](../paper.pdf) · [LaTeX](../paper.tex)

The [Q473Plus](Q473Plus) directory contains 1,505 modules. The last incremental build of this snapshot, batch 650, compiled one module and reused 1,504 cached results. The [Q473](Q473) directory supplies 521 modules from the earlier qualitative development. Its hypotheses are recorded in the [original project](../../Uniform%20torsion%20over%20solvable%20extensions/Lean).

[Q473Plus.lean](Q473Plus.lean) imports the extension. Start with [Lie](Q473Plus/Lie) for the recurrence, [Surface](Q473Plus/Surface) for the surface constructions, [Volume](Q473Plus/Volume) for the tower estimates and [Effect](Q473Plus/Effect) for the effective arguments. Formalization of the geometric inputs to the threshold algorithm in Section 4 is ongoing.

## Building

Use Lean 4.36.0 and mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run these commands from this directory.

```sh
lake exe cache get
lake build Q473Plus
```

To inspect an individual result, open its module and read the hypotheses of the theorem together with any structures it accepts. A module can compile while a geometric or arithmetic hypothesis still needs a proof. The aggregate import file was assembled for this release. The build figures refer to individual modules.

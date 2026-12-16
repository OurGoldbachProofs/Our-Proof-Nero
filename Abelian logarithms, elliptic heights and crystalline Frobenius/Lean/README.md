# Q484 · Lean sources

[Paper](../paper.pdf) · [LaTeX](../paper.tex)

The snapshot contains 10,872 mathematical modules and 40 files in [Checker](Q484/Checker). The [module index](source-status.tsv) lists the SHA-256 digest and build status of each mathematical module. Of these, 10,860 have a matching successful build record and a complete set of recorded project dependencies. The remaining 12 files are included as work in progress.

[Q484.lean](Q484.lean) imports the 10,860 modules marked `pass`. Files marked `pending` and the checker scripts can be inspected separately. The checker scripts include individual audit batches. At the time of the snapshot, 10 of the 51 statements tracked for the paper had passed review of their full chains of dependencies.

## Building

Use Lean 4.36.0 and mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run these commands from this directory.

```sh
lake exe cache get
lake build Q484
```

To inspect an individual result, open its module and read the hypotheses of the theorem together with any structures it accepts. A module can compile while a geometric or arithmetic hypothesis still needs a proof. The aggregate import file was assembled for this release. The build figures refer to individual modules.

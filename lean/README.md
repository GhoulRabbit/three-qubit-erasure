# Lean checks for the erasure estimates

The eight proof modules and [aggregate import](ErasureProof.lean) accompany [version 2.0](../paper.pdf#page=20). The audit covers 41 theorems.

| File | Verified mathematical content | Inputs from the paper |
|---|---|---|
| [Gram](ErasureProof/Gram.lean) | Diagonal dominance of the residual implies a quadratic form bound. Pass to finite real Gram coordinates. Verify the two quartic constants and the three-site interior comparison. | The exact residual data and coefficient identity are checked by the [integer programs](../README.md). Matrix-to-coordinate identification is analytic. |
| [Fifth](ErasureProof/Fifth.lean) | The one-site fifth-moment constant, equality in its rational bound, the support-size estimate and the implication for rank at most 2^(n/4). | The raw sixth-to-fifth comparison is a hypothesis of rank_reduction. |
| [Shift](ErasureProof/Shift.lean) | The translated cubic remainder, clipping and summation. | The ordered singular values obey the min–max perturbation bound. |
| [Effective](ErasureProof/Effective.lean) | Fourth-moment constant, interpolation endgame, translation inequality and rational bounds giving 1/32. | The moment hypotheses of effective and effective_gap are supplied by the trace and norm estimates in Section 5. |
| [Sparse](ErasureProof/Sparse.lean) | Rounding, size control and convergence for any prescribed sequence of deficits. | The finite padding inequality and lower bound are explicit assumptions. |
| [Levels](ErasureProof/Levels.lean) | Polynomial losses vanish under tensor powers, including a finite family of spectral contributions. | Multiplicativity, the count of levels and the spectral triangle bound are paper arguments. |
| [Profile](ErasureProof/Profile.lean) | Curvature polynomial, differentiated log odds, strict negativity and threshold identities. | The tilt is identified with the polynomial odds in the text. |
| [Tilt](ErasureProof/Tilt.lean) | Strict concavity and strict decrease of the ratio in Lemma 7.2, with derivative three at zero. | The function odds(x) in Lean is twice L(x/2) in the paper. |

The trace-square identity, matrix tensorization, singular-value inequalities, rank interpolation and the probabilistic proof of the Hamming asymptotics are outside this Lean check. The main results have partial formal coverage.

## Lean 4.37.1

9 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

All 41 axiom sets agree with the Lean 4.19.0 record.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/three-qubit-erasure/tree/f7b2e2380e6609beb76ad5fbb82247fe27043973).

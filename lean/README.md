# Lean checks for the erasure estimates

This folder accompanies [version 2.0](../paper.pdf#page=20). The checks use Lean 4.19.0 and the mathlib commit recorded in [lakefile.toml](lakefile.toml). With Python 3.10 or later on the path, run here

```sh
lake update
lake exe cache get
lake env python verify.py --report reproduced.txt
```

[The verifier](verify.py) rebuilds the eight source modules and [aggregate import](ErasureProof.lean) in temporary directories with warnings treated as errors. It then checks the names and axiom dependencies of all 41 theorems. The [recorded output](verification.txt) lists source hashes and each dependency set. Only propext, Quot.sound and Classical.choice are allowed.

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

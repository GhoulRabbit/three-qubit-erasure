# Sharp hypercontractivity for erasure on three qubits

Zirun Nie · Qiuzhen College, Tsinghua University · 20 December 2026 · Version 2.0

[Paper](paper.pdf) · [TeX](paper.tex) · [Exact certificate](grams.json) · [Integer verifier](verify.py) · [Preprint page](https://ghoulrabbit.github.io/three-qubit-erasure/)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/three-qubit-erasure/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/three-qubit-erasure/tree/f7b2e2380e6609beb76ad5fbb82247fe27043973). The manuscript remains at version 2.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Independent retention of three qubits

Can three qubits be retained independently with probability 2/5?

[Yi Yu, *Hypercontractivity for qubit erasure channels*, Open problems](https://github.com/yy5652-hash/open-research-notes-2026/blob/25e6a067f1ce82066b5d09dcb91c142690645d0f/erasure_hypercontractivity/PUBLIC_NOTE.md#open-problems) asks for the global inequality at (n,p,q,r) = (3,3,6,2/5). See also the [archived note, v1.1](https://doi.org/10.5281/zenodo.24658452) and [Bao, Dong, Ou and Yao, Eq. (10) and Section 1.3](https://arxiv.org/html/2311.14321v2#S1.SS3).

**Yes.** Use the normalized trace τ = Tr/8. For the retained set R, the map E_R takes the normalized partial trace over omitted sites and restores identity factors. Write ‖X‖ₚ = (τ|X|ᵖ)^(1/p). The inequality

$$
\sum_{R\subseteq\{1,2,3\}} r^{|R|}(1-r)^{3-|R|}\|E_R X\|_6^6\le\|X\|_3^6
$$

holds for all complex 8 × 8 matrices exactly when 0 ≤ r ≤ 2/5. Equality for those rates holds precisely for scalar matrices. Theorem 1.1 gives the optimal threshold (p−1)/(q−1) throughout an open neighborhood of (3,6), with no explicit radius. Section 4.1 quantifies the transition from quadratic stability in the interior to quartic stability at the threshold.

**三量子位擦除信道的 3 到 6 超收缩阈值是多少？** 每个量子位独立保留，最优保留概率恰为 2/5。结论覆盖任意复矩阵，包括纠缠输入。等号恰在标量矩阵取得。额外站点可在固定局部基下为对角形式，四个及以上任意量子位的推广仍待解决。

## Bounds for arbitrary numbers of qubits

Throughout, retention is 2/5 and F denotes the flagged sixth moment with normalized traces. The unrestricted inequality on all tensor powers remains open.

* [Theorem 5.1](paper.pdf#page=11) treats every complex translate zI + X for n ≥ 24 and effective rank (Tr |X|)²/Tr |X|² ≤ 2^(n/4). The sixth-moment gap is at least (3|z|⁴ τ|X|² + (τ|X|³)²)/32. The coefficient tends uniformly to one for effective rank o((3125/2048)^(n/2)). The unshifted estimate has a separate test using the 12/5 moment.
* [Theorem 6.1](paper.pdf#page=13) reduces the unrestricted question to projections of rank 2^n/n for n a power of two. Does the largest F at that rank decay as n^(−2+o(1))? Any counterexample on any matrix forces a fixed power improvement over n^(−2) at every sufficiently large such n. [Proposition 6.2](paper.pdf#page=15) gives a duality between the maximum moments and regularized norms.
* [Theorem 7.1](paper.pdf#page=16) identifies the optimal exponential rate at every rank for diagonal projections. The same rate holds for arbitrary subspaces of ranks at most 2^(0.033 n). [Theorem 8.1](paper.pdf#page=18) gives the leading constant and the first exponential correction for Hamming balls, with any tie breaking. The comparison at rank 2^n/n costs a factor of order (log n)² relative to the conjectured upper bound.

**任意多个量子比特的 3 到 6 超收缩可以只检验一个秩吗？** 每个维数取 n = 2^j 个量子比特，只需在秩为 2^n/n 的所有正交投影上控制六阶矩的衰减指数。基串按正号个数降序排列，取前 2^n/n 个张成的子空间，所得六阶矩与 1/(n²(log n)²) 之比趋于文中给出的常数。任意子空间能否把它提高一个固定的 n 的正幂，仍待解决。

The three-site certificate uses two copies, local swaps and Pauli supports. The new higher-dimensional bounds also use [the crossing norm theorem](https://ghoulrabbit.github.io/quantum-erasure-hypercontractivity/). Compare [local contraction on an L⁴ neighborhood](https://ghoulrabbit.github.io/local-hypercontractivity/) and [Lei Yu's classical stability exponent](https://arxiv.org/abs/2102.06935).

## Verification of the finite part of the proof

Use Python 3.10 or later. The main proof check reads only the certificate and uses standard-library integer arithmetic.

```sh
python -I -S -B verify.py
```

[Recorded run](verification.txt). The certificate has SHA-256 `3d9516f89f34d7ebc54fc35c0bbbd09db57d0a6095e4d5cb6090b833fb65a4c5`. All 34 Gram matrices strictly exceed I/60. Exact comparison after symmetry reduction covers 1,633 monomial orbits.

An independent implementation tests the local matrix products directly, checks positivity by all 2,202 leading principal minors, and enumerates the coefficient classes without identifying monomials under permutations of sites or Pauli labels. For this extra check use Python and PowerShell 7 with .NET 8 or later. Run the commands from the repository root. The Python step writes the intermediate file `audit/tables.bin`.

```powershell
Set-Location audit
python -I -S -B independent.py ../grams.json
./fullcheck.ps1
```

[Independent Python source](audit/independent.py) · [C# source](audit/FullAudit.cs) · [Runner](audit/fullcheck.ps1) · [Positivity log](audit/positivity.txt) · [Coefficient log](audit/enumeration.txt)

These two exact checks cover Lemma 2.2. The analytic extensions are proved in the text.

## Formal and numerical checks

[Lean source and instructions](lean/README.md) · [Recorded build and axiom audit](lean/verification-4.37.1.json) · [Further tests](checks/README.md)

The eight Lean modules cover 41 auxiliary statements, including diagonal dominance, moment inequalities, a tensor-power limit with explicit hypotheses and strict concavity of the tilted log odds. The full matrix arguments and the moderate-deviation proof are on paper. Numerical examples do not enter the proofs.

## Citation

Zirun Nie. *Sharp hypercontractivity for erasure on three qubits*. Version 2.0, 20 December 2026. [Preprint](https://ghoulrabbit.github.io/three-qubit-erasure/). [Citation metadata](CITATION.cff).

[First edition, 16 December 2026](https://github.com/GhoulRabbit/three-qubit-erasure/tree/v1.0) · [Current edition](https://github.com/GhoulRabbit/three-qubit-erasure/tree/v2.0)

Astra, an AI assistant from OpenAI, developed the proofs, prepared the manuscript and performed partial formal checks. The acknowledgment identifies the separate agent's contributions to the original audit.

PDF SHA-256 `cb65fc8925b2fe9221505fe81d8ed3969722f759958aafdfa5cf95dbfa490d03`

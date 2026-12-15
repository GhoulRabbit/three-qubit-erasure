# Sharp hypercontractivity for erasure on three qubits

Zirun Nie · Qiuzhen College, Tsinghua University · 16 December 2026 · Version 1.0

[Paper](paper.pdf) · [TeX](paper.tex) · [Exact certificate](grams.json) · [Integer verifier](verify.py) · [Preprint page](https://ghoulrabbit.github.io/three-qubit-erasure/)

## Can three qubits be retained independently with probability 2/5?

[Yi Yu, *Hypercontractivity for qubit erasure channels*, Open problems](https://github.com/yy5652-hash/open-research-notes-2026/blob/25e6a067f1ce82066b5d09dcb91c142690645d0f/erasure_hypercontractivity/PUBLIC_NOTE.md#open-problems) asks for the global inequality at (n,p,q,r) = (3,3,6,2/5). See also the [archived note, v1.1](https://doi.org/10.5281/zenodo.24658452) and [Bao, Dong, Ou and Yao, Eq. (10) and Section 1.3](https://arxiv.org/html/2311.14321v2#S1.SS3).

**Yes.** Use the normalized trace τ = Tr/8. For the retained set R, the map E_R takes the normalized partial trace over omitted sites and restores identity factors. Write ‖X‖ₚ = (τ|X|ᵖ)^(1/p). The inequality

$$
\sum_{R\subseteq\{1,2,3\}} r^{|R|}(1-r)^{3-|R|}\|E_R X\|_6^6\le\|X\|_3^6
$$

holds for all complex 8 × 8 matrices exactly when 0 ≤ r ≤ 2/5. Equality for those rates holds precisely for scalar matrices. Theorem 1.1 gives the optimal threshold (p−1)/(q−1) throughout an open neighborhood of (3,6), with no explicit radius. Section 4.1 quantifies the transition from quadratic stability in the interior to quartic stability at the threshold.

**三量子位擦除信道的 3 到 6 超收缩阈值是多少？** 每个量子位独立保留，最优保留概率恰为 2/5。结论覆盖任意复矩阵，包括纠缠输入。等号恰在标量矩阵取得。额外站点可在固定局部基下为对角形式，四个及以上任意量子位的推广仍待解决。

The earlier [asymptotic estimates](https://ghoulrabbit.github.io/quantum-erasure-hypercontractivity/) concern varying spectra, exponent ratios and unrestricted tensor powers. The present certificate uses two copies, local swaps and Pauli supports at fixed dimension. The proof is independent of those estimates.

## Reproduce the finite part of the proof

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

The two checks cover Lemma 2.2. The extensions to positive and general complex inputs, the perturbation in the exponents and the stability bounds are proved analytically in the paper. Neither the full proof nor the analytic arguments have been formalized in Lean.

## Citation

Zirun Nie. *Sharp hypercontractivity for erasure on three qubits*. Version 1.0, 16 December 2026. [Preprint](https://ghoulrabbit.github.io/three-qubit-erasure/). [Citation metadata](CITATION.cff).

The acknowledgment in the paper describes the role of Astra in the proof, checks and writing.

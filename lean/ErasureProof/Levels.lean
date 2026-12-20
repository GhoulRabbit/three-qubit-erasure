import ErasureProof.Fifth
import Mathlib.Analysis.SpecificLimits.Normed
open Filter Topology Finset
namespace Erasure

/-- If the k-fold inequality loses only a polynomial factor from
    the count of distinct nonzero spectral levels, remove this factor. -/
theorem remove_polynomial {a b : ℝ} (hb : 0 ≤ b) {s : ℕ}
    (h : ∀ k : ℕ, a^k ≤ ((k : ℝ)+1)^s * b^k) : a ≤ b := by
  by_cases hzero : b = 0
  · simpa [hzero] using h 1
  have b0 := lt_of_le_of_ne hb (Ne.symm hzero)
  by_contra! hlt
  have hr := (one_lt_div b0).mpr hlt
  have ht := tendsto_pow_const_div_const_pow_of_one_lt s hr
  have he := (ht.const_mul (2^s : ℝ)).eventually (gt_mem_nhds
    (show (2:ℝ)^s*0 < 1 by simp))
  obtain ⟨k, hk, h1⟩ := (he.and (eventually_ge_atTop (1:ℕ))).exists
  have h2 : 1 ≤ (k : ℝ) := by exact_mod_cast h1
  have hm := pow_le_pow_left₀ (show (0:ℝ) ≤ k + 1 by positivity)
    (show (k:ℝ)+1 ≤ 2*k by linarith) s
  change (2:ℝ)^s * ((k:ℝ)^s / (a/b)^k) < 1 at hk
  rw [← mul_div_assoc, ← mul_pow, div_lt_one (by positivity : 0 < (a/b)^k),
    div_pow, lt_div_iff₀ (by positivity : 0 < b^k)] at hk
  exact not_lt_of_ge ((h k).trans (mul_le_mul_of_nonneg_right hm (pow_nonneg hb k))) hk

/-- A finite family of spectral contributions bounded term by term. -/
theorem tensor_levels {a b : ℝ} (hb : 0 ≤ b) {s : ℕ}
    (r : ℕ → ℕ) (w : ∀ k, Fin (r k) → ℝ) (hcard : ∀ k, r k ≤ (k+1)^s)
    (htriangle : ∀ k : ℕ, a^k ≤ ∑ i, w k i)
    (hproj : ∀ k i, w k i ≤ b^k) : a ≤ b := by
  apply remove_polynomial hb (s := s)
  intro k
  calc
    _ ≤ ∑ i, w k i := htriangle k
    _ ≤ ∑ _ : Fin (r k), b^k := sum_le_sum fun i _ => hproj k i
    _ = (r k : ℝ) * b^k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) (pow_nonneg hb k)

end Erasure

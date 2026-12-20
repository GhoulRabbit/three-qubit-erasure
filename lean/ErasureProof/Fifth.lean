import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

noncomputable section
namespace Erasure
open Finset

/-- Use the fifth roots of the nonzero singular values. -/
theorem input_holder {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i ^ 12)^5 ≤ (k : ℝ) * (∑ i, x i ^ 15)^4 := by
  have b := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (univ : Finset (Fin k)) (f := fun i => x i ^ 12) (p := (5:ℝ)/4) (by norm_num)
    (fun i _ => pow_nonneg (hx i) 12)
  have e (i : Fin k) : (x i ^ 12)^((5:ℝ)/4) = x i ^ 15 := by
    rw [← Real.rpow_natCast_mul (hx i), show ((12:ℕ):ℝ)* (5/4)=((15:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  simp only [e, card_univ, Fintype.card_fin] at b
  have s := sum_nonneg (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin k))) => pow_nonneg (hx i) 12)
  have b4 := pow_le_pow_left₀ (Real.rpow_nonneg s _) b 4
  rw [← Real.rpow_mul_natCast s, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)] at b4
  rw [show ((5:ℝ)/4) * ((4:ℕ):ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show ((5:ℝ)/4-1) * ((4:ℕ):ℝ) = ((1:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_one] at b4
  exact b4

/-- Positivity certificate in u = (1+t²)² ≥ 1. -/
theorem sharp_factor {u : ℝ} (hu : 1 ≤ u) :
    3125 * (2*u-1)^4 ≤ 8192 * u^5 := by
  have h : 0 ≤ u - 1 := sub_nonneg.mpr hu
  rw [← sub_nonneg, show 8192*u^5-3125*(2*u-1)^4 =
       (2*u-5)^2 * (563+2524*(u-1)+3884*(u-1)^2+2048*(u-1)^3) by ring]
  positivity

theorem equality_case {u : ℝ} (hu : 1 ≤ u) :
    3125 * (2*u-1)^4 = 8192 * u^5 ↔ 2*u = 5 := by
  have h : 0 ≤ u-1 := sub_nonneg.mpr hu
  have hpos : 0 < 563+2524*(u-1)+3884*(u-1)^2+2048*(u-1)^3 := by positivity
  have hfactor : 8192*u^5-3125*(2*u-1)^4 =
       (2*u-5)^2 * (563+2524*(u-1)+3884*(u-1)^2+2048*(u-1)^3) := by ring
  constructor
  · intro he
    have hz := mul_eq_zero.mp (hfactor.symm.trans (sub_eq_zero.mpr he.symm))
    have hh := hz.resolve_right hpos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  · intro he
    rw [sub_eq_zero.mpr he, zero_pow (by decide : 2 ≠ 0), zero_mul] at hfactor
    exact (sub_eq_zero.mp hfactor).symm

theorem oneSite (t : ℝ) :
    3125 * (3/5 + ((1+t)^5+(1-t)^5)/5)^4 ≤ 8192 * (1+t^2)^10 := by
  have ha : 0 ≤ t^2 := sq_nonneg _
  have h : 1 ≤ (1+t^2)^2 := by nlinarith
  have hh := sharp_factor h
  rw [show (3:ℝ)/5 + ((1+t)^5+(1-t)^5)/5 = 2*(1+t^2)^2-1 by ring,
    show (1+t^2)^10 = ((1+t^2)^2)^5 by ring]
  exact hh

theorem quarter_rate {n k : ℕ} (hk : k^4 ≤ 2^n) :
    2048^n * k^2 ≤ 3125^n := by
  have h : (2048^n * k^2)^2 ≤ (3125^n : ℕ)^2 := by
    rw [mul_pow, ← pow_mul k 2 2, pow_right_comm 2048 n 2, pow_right_comm 3125 n 2]
    calc
      _ ≤ (2048^2)^n * 2^n := Nat.mul_le_mul_left _ hk
      _ = (2048^2*2)^n := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left (by norm_num) _
  by_contra! h'
  exact not_lt_of_ge h (Nat.pow_lt_pow_left h' (by norm_num))

theorem rank_reduction {n k : ℕ} {f : ℝ} (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hk : 2048^n * k^2 ≤ 3125^n)
    (hmap : 3125^n * f^4 ≤ 8192^n * ((∑ i, x i ^ 12)/(2:ℝ)^n)^10) :
    f ≤ ((∑ i, x i ^ 15)/(2:ℝ)^n)^2 := by
  have hu := input_holder x hx
  have hk' : (2048:ℝ)^n * (k:ℝ)^2 ≤ 3125^n := by exact_mod_cast hk
  have hs : 0 ≤ ∑ i, x i ^ 12 := sum_nonneg (fun i _ => by positivity)
  have hh := pow_le_pow_left₀ (pow_nonneg hs 5) hu 2
  rw [← pow_mul, mul_pow, ← pow_mul] at hh
  have hd : (0:ℝ)<2^n := by positivity
  have hp : (0:ℝ)<3125^n := by positivity
  have ht : 8192^n * (k:ℝ)^2 ≤ 3125^n * ((2:ℝ)^n)^2 := by
    calc
      _ = (2048^n*(k:ℝ)^2)*((2:ℝ)^n)^2 := by
        rw [show (8192:ℝ) = 2048 * 2^2 by norm_num,mul_pow,pow_right_comm 2 2 n]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk' (by positivity)
  have hbound : f^4 ≤ (((∑ i, x i ^ 15)/(2:ℝ)^n)^2)^4 := by
    apply le_of_mul_le_mul_left _ hp
    refine hmap.trans ?_
    rw [← pow_mul,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc]
    change 8192^n * (∑ i, x i ^ 12)^10 / (2^n)^10 ≤ 3125^n * (∑ i, x i ^ 15)^8 / (2^n)^8
    rw [show ((2:ℝ)^n)^10 = (2^n)^2 * (2^n)^8 by ring, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity : (0:ℝ)< (2^n)^2)]
    calc
      _ ≤ 8192^n * ((k:ℝ)^2 * (∑ i, x i ^ 15)^8) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (8192^n*(k:ℝ)^2)*(∑ i, x i ^ 15)^8 := by ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ (∑ i, x i ^ 15)^8 by positivity)
        convert H using 1
        ring
  by_contra! h
  exact not_lt_of_ge hbound (pow_lt_pow_left₀ h (sq_nonneg _) (by norm_num))

end Erasure
end

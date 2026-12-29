import ErasureProof.Fifth

noncomputable section
namespace Erasure
open Finset

variable {I A S : Type*} [Fintype I] [Fintype A] [Fintype S]

def quad (M : I → I → ℝ) (x : I → ℝ) :=
  ∑ i, ∑ j, M i j * x i * x j

theorem squares (L : I → A → ℝ) (x : I → ℝ) :
    0 ≤ quad (fun i j => ∑ a, L i a * L j a) x := by
  unfold quad
  simp only [Finset.sum_mul]
  simp_rw [show ∀ i j a, L i a * L j a * x i * x j =
      L i a * x i * (L j a * x j) from fun i j a => by ring]
  simp_rw [show ∀ i, (∑ j, ∑ a, L i a * x i * (L j a * x j)) =
      ∑ a, ∑ j, L i a * x i * (L j a * x j) from fun i => sum_comm]
  rw [sum_comm]
  refine sum_nonneg fun a _ => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_self_nonneg _

theorem cross_abs (c u v : ℝ) : -|c| * u^2 + -( |c| * v^2) ≤ 2*(c*u*v) := by
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sq_nonneg (u+v))]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (u-v))]

theorem offdiag (C : I → I → ℝ) (symm : ∀ i j, C i j = C j i) (x : I → ℝ) :
    -(∑ i, (∑ j, |C i j|)* x i ^ 2) ≤ quad C x := by
  have h := Finset.sum_le_sum (s := (univ : Finset I)) fun i _ =>
    Finset.sum_le_sum (s := (univ : Finset I)) fun j _ => cross_abs (C i j) (x i) (x j)
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have eq : (∑ i, ∑ j, |C i j| * x j ^ 2) = ∑ i, ∑ j, |C i j| * x i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm j i]
  rw [eq] at h
  unfold quad
  simp only [Finset.sum_mul]
  linarith

/-- The strict row check on the residual implies the non-strict margin
    used below. C has the off-diagonal entries of the scaled residual. -/
theorem margin [DecidableEq I] (M C : I → I → ℝ) (L : I → A → ℝ) (d : I → ℝ)
    {rho : ℝ} (symm : ∀ i j, C i j = C j i)
    (row : ∀ i, (∑ j, |C i j|) ≤ d i)
    (decomp : ∀ i j, M i j = (∑ a, L i a * L j a) + C i j +
      if i = j then d i + rho else 0)
    (x : I → ℝ) : rho * (∑ i, x i ^ 2) ≤ quad M x := by
  have split : quad M x = quad (fun i j => ∑ a, L i a * L j a) x +
      quad C x + ∑ i, (d i + rho) * x i ^ 2 := by
    unfold quad
    simp only [decomp, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true, sq, mul_assoc]
  have hle := Finset.sum_le_sum (s := (univ : Finset I)) fun i _ =>
    mul_le_mul_of_nonneg_right (row i) (sq_nonneg (x i))
  rw [split]
  simp only [add_mul, sum_add_distrib, ← mul_sum]
  linarith [squares L x, offdiag C symm x]

/-- Pass from quadratic forms to a family of Gram matrices in real
    coordinates. Take the coordinates of each sector's projected vector. -/
theorem gram_family (M : S → I → I → ℝ) (g : S → I → A → ℝ) {rho : ℝ}
    (hm : ∀ s x, rho * (∑ i, x i ^ 2) ≤ quad (M s) x) :
    rho * (∑ s, ∑ i, ∑ a, g s i a ^ 2) ≤
      ∑ s, ∑ i, ∑ j, M s i j * (∑ a, g s i a * g s j a) := by
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h := Finset.sum_le_sum (s := (univ : Finset A)) fun a _ =>
    hm s (fun i => g s i a)
  unfold quad at h
  rw [← mul_sum, sum_comm, sum_comm (f := fun a i => ∑ j, M s i j * g s i a * g s j a)] at h
  simp_rw [show ∀ i, (∑ a, ∑ j, M s i j * g s i a * g s j a) =
      ∑ j, ∑ a, M s i j * g s i a * g s j a from fun _ => sum_comm] at h
  simpa only [mul_assoc, mul_sum] using h

theorem quartic (v w : ℝ) : (v+w)^2/65 ≤ v^2/60+w^2/5 := by
  nlinarith [sq_nonneg (v-12*w)]

theorem boundary (v w : ℝ) : 27/1745*(v+w)^2 ≤ v^2/60+27/125*w^2 := by
  nlinarith [sq_nonneg (25*v-324*w)]

def flag (r a b c d : ℝ) :=
  (1-r)^3*a+3*r*(1-r)^2*b+3*r^2*(1-r)*c+r^3*d

theorem interior {r a b c d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2/5)
    (hab : a ≤ b) (hbc : b ≤ c) :
    ((2/5)^3 - r^3)*(d-a) ≤ flag (2/5) a b c d - flag r a b c d := by
  have ha : 0 ≤ 3/5-r := by linarith
  have hb : 0 ≤ 2/5-r := by linarith
  have h₁ := mul_nonneg hb (sub_nonneg.mpr hab)
  have h₂ := mul_nonneg hb (sub_nonneg.mpr hbc)
  have he :
      flag (2/5) a b c d - flag r a b c d - ((2/5)^3-r^3)*(d-a) =
      3*((2/5-r)*(b-a))*(3/5-r) + 3*((2/5-r)*(c-b))*(6/25+r*(3/5-r)) := by unfold flag; ring
  apply sub_nonneg.mp
  rw [he]
  positivity

end Erasure
end

import ErasureProof.Fifth

noncomputable section
namespace Erasure
open Finset

/-- The scalar Bregman remainder at the identity. -/
def phi (u : ℝ) : ℝ := (u-1)^2*(u+1/2)

theorem phi_identity (u : ℝ) : phi u = u^3 - 3/2*u^2+1/2 := by
  unfold phi
  ring

theorem phi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phi u := by
  unfold phi
  positivity

/-- For the ordered singular values of I+X and X, s ≤ u+1. -/
theorem phi_clipped {u s : ℝ} (hu : 0 ≤ u) (h : s ≤ u+1) :
    s^3 - 9/2*s^2 ≤ phi u := by
  by_cases h' : s ≤ 2
  · exact le_trans (by nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 9/2-s by linarith)] :
      s^3-9/2*s^2 ≤ 0) (phi_nonneg hu)
  · have h1 : 0 ≤ s-2 := by linarith
    have h2 : s-2 ≤ u-1 := by linarith
    calc
      _ ≤ (s-2)^2*(s-1/2) := by linarith
      _ ≤ (u-1)^2*(u+1/2) := mul_le_mul (pow_le_pow_left₀ h1 h2 2)
          (by linarith) (by linarith) (sq_nonneg _)
      _ = _ := rfl

/-- The lower bound after summing singular values, before using a tail estimate. -/
theorem phi_sum {d : ℕ} (u s : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i, s i ≤ u i+1) :
    (0 ≤ ∑ i, phi (u i)) ∧
    (∑ i, s i ^ 3) - 9/2*(∑ i, s i ^ 2) ≤ ∑ i, phi (u i) := by
  constructor
  · exact sum_nonneg (fun i _ => phi_nonneg (hu i))
  · rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => phi_clipped (hu i) (h i)

end Erasure
end

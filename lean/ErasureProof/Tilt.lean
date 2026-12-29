import ErasureProof.Profile
import Mathlib.Analysis.Convex.Deriv

noncomputable section
namespace Erasure

theorem odds_concave : StrictConcaveOn ℝ (Set.Ici 0) odds := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr
      fun x => (odds_deriv x).continuousAt).continuousOn
  · rw [interior_Ici]
    exact fun x hx => strict_curvature hx

theorem odds_origin : odds 0 = 0 := by
  simp [odds,a0,b0]

theorem odds_ratio : StrictAntiOn (fun x => odds x / x) (Set.Ioi 0) := by
  intro x hx y hy h
  have x0 : 0 < x := hx
  have y0 : 0 < y := hy
  have q := odds_concave.2 (Set.mem_Ici.mpr le_rfl : (0:ℝ) ∈ Set.Ici 0)
    (Set.mem_Ici.mpr y0.le) y0.ne (sub_pos.mpr ((div_lt_one y0).mpr h))
    (div_pos x0 y0) (sub_add_cancel 1 (x/y))
  simp only [smul_eq_mul, odds_origin, mul_zero, zero_add, div_mul_cancel₀ _ y0.ne'] at q
  rw [div_mul_eq_mul_div, div_lt_iff₀ y0] at q
  exact (div_lt_div_iff₀ y0 x0).mpr (by linarith)

theorem slope_origin : HasDerivAt odds 3 0 := by
  have h : slope 0 = 3 := by norm_num [slope, a0, a1, b0, b1]
  rw [← h]
  exact odds_deriv 0

end Erasure
end

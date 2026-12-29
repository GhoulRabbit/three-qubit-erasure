import ErasureProof.Fifth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Erasure

/-- At z = exp(2u) these are the numerator and denominator in the
    correction to the log odds of a single sign under exponential tilt. -/
def a0 (z : ℝ) := 64*z^5+3*(1+z)^5
def a1 (z : ℝ) := 320*z^5+15*z*(1+z)^4
def a2 (z : ℝ) := 1600*z^5+15*z*(1+z)^4+60*z^2*(1+z)^3
def b0 (z : ℝ) := 64+3*(1+z)^5
def b1 (z : ℝ) := 15*z*(1+z)^4
def b2 (z : ℝ) := 15*z*(1+z)^4+60*z^2*(1+z)^3

def curvatureNumerator (z : ℝ) :=
    (b2 z * b0 z - b1 z ^2) * a0 z ^2 - (a2 z * a0 z - a1 z ^2) * b0 z ^2

set_option maxHeartbeats 800000 in
theorem odds_identity (z : ℝ) :
    curvatureNumerator z =
    192960 * (z^19-z) + 1543680 * (z^18-z^2) + 5273280 * (z^17-z^3) +
    9423360 * (z^16-z^4) + 28272000 * (z^15-z^5) + 68766720 * (z^14-z^6) +
    88191360 * (z^13-z^7) + 73781760 * (z^12-z^8) + 46936320 * (z^11-z^9) := by
  unfold curvatureNumerator b2 b1 b0 a2 a1 a0
  ring

theorem odds_sign {z : ℝ} (hz : 1 < z) : 0 < curvatureNumerator z := by
  rw [odds_identity]
  have h (j k : ℕ) (h : k < j) : 0 < z^j-z^k :=
    sub_pos.mpr (pow_lt_pow_right₀ hz h)
  have p1 := h 19 1 (by decide)
  rw [pow_one] at p1
  have p2 := h 18 2 (by decide)
  have p3 := h 17 3 (by decide)
  have p4 := h 16 4 (by decide)
  have p5 := h 15 5 (by decide)
  have p6 := h 14 6 (by decide)
  have p7 := h 13 7 (by decide)
  have p8 := h 12 8 (by decide)
  have p9 := h 11 9 (by decide)
  positivity

open Real

def odds (x : ℝ) := x + log (a0 (exp x)) - log (b0 (exp x))
def slope (x : ℝ) := 1 + a1 (exp x) / a0 (exp x) - b1 (exp x) / b0 (exp x)

theorem tiltDerivatives (x : ℝ) :
    HasDerivAt (fun y => a0 (exp y)) (a1 (exp x)) x ∧
    HasDerivAt (fun y => b0 (exp y)) (b1 (exp x)) x ∧
    HasDerivAt (fun y => a1 (exp y)) (a2 (exp x)) x ∧
    HasDerivAt (fun y => b1 (exp y)) (b2 (exp x)) x := by
  have h := hasDerivAt_exp x
  have H := h.const_add 1
  have u := (h.pow 5).const_mul 64
  have v := (H.pow 5).const_mul 3
  have w := ((h.const_mul 15).mul (H.pow 4))
  unfold a0 b0 a1 b1 a2 b2
  refine ⟨?_,?_,?_,?_⟩
  · convert u.add v using 1; ring
  · convert v.const_add 64 using 1; ring
  · convert ((h.pow 5).const_mul 320).add w using 1; simp only [Pi.pow_apply]; ring
  · convert w using 1; simp only [Pi.pow_apply]; ring

theorem odds_deriv (x : ℝ) : HasDerivAt odds (slope x) x := by
  obtain ⟨ha,hb,_⟩ := tiltDerivatives x
  have ha0 : 0 < a0 (exp x) := by unfold a0; positivity
  have hb0 : 0 < b0 (exp x) := by unfold b0; positivity
  exact ((hasDerivAt_id' x).add (ha.log ha0.ne')).sub (hb.log hb0.ne')

theorem slope_deriv (x : ℝ) : HasDerivAt slope
    (-curvatureNumerator (exp x) / (a0 (exp x)^2*b0 (exp x)^2)) x := by
  obtain ⟨ha,hb,ha',hb'⟩ := tiltDerivatives x
  have ha0 : 0 < a0 (exp x) := by unfold a0; positivity
  have hb0 : 0 < b0 (exp x) := by unfold b0; positivity
  have d := ((ha'.div ha ha0.ne').const_add 1).sub (hb'.div hb hb0.ne')
  unfold slope
  convert d using 1
  unfold curvatureNumerator
  field_simp
  ring

theorem strict_curvature {x : ℝ} (hx : 0 < x) : deriv (deriv odds) x < 0 := by
  have h : deriv odds = slope := funext fun y => (odds_deriv y).deriv
  rw [h,(slope_deriv x).deriv]
  have h1 := odds_sign (one_lt_exp_iff.mpr hx)
  apply div_neg_of_neg_of_pos (neg_neg_of_pos h1)
  unfold a0 b0
  positivity

theorem threshold_stationary (s : ℝ) :
    (6 + 12*s + 6/5*s^2)*(1+s) - 3*(1+6*s+6*s^2+2/5*s^3)
      = 3 - 24/5*s^2 := by ring

theorem threshold_tilt {t : ℝ} (h : 8*t^4 = 5) :
    (3*t+8*t^3+12/5*t^5)*(1+t^2) =
      (2*t)*(1+6*t^2+6*t^4+2/5*t^6) := by
  linear_combination (t^3/5-t/5)*h

end Erasure
end

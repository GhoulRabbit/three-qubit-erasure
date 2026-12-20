import ErasureProof.Shift
noncomputable section
namespace Erasure

theorem oneSite4 (t : ℝ) :
    25*(3/5+((1+t)^4+(1-t)^4)/5) ≤ 26*(1+t^2)^2 := by
  linarith [sq_nonneg (1-4*t^2)]

theorem constants : (26/25:ℝ)^24 < 8192/3125 := by norm_num

/-- l = sqrt(A), b = m₃, t = μ^(1/4). -/
theorem mixed {l b t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (h : l^3 ≤ t^2*b) :
    3*l*b ≤ 3*l^2+b^2 ∧ 3*l^4 ≤ t^2*(3*l^2+b^2) ∧
    2*l^2*b ≤ t*(3*l^2+b^2) := by
  have h1 : 3*l*b ≤ 3*l^2+b^2 := by
    linarith [sq_nonneg (2*b-3*l),sq_nonneg l]
  have h2 : l^4 ≤ t^2*(l*b) := by linarith [mul_le_mul_of_nonneg_right h hl]
  refine ⟨h1, by linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)], ?_⟩
  have h3 : 4*l*b^3 ≤ (3*l^2+b^2)^2 := by
    linarith [sq_nonneg ((2*l-b)*b),sq_nonneg (l*b),sq_nonneg (l^2)]
  have h4 : (2*l^2*b)^2 ≤ (t*(3*l^2+b^2))^2 := by
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg t),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg b)]
  by_contra! h'
  exact not_lt_of_ge h4 (pow_lt_pow_left₀ h' (by positivity) (by norm_num))

/-- Sharp unshifted coefficient via log-convexity and an effective rank.
    r = m₁, l = sqrt(A), v = (m_(12/5))^(5/2), c = C^n. -/
theorem effective {l b v c r f : ℝ} (hl : 0 < l) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : l^4 ≤ r*b) (hi : v ≤ l^3*b) (hf : f ≤ c*v) :
    f ≤ c*(r/l)*b^2 := by
  have hh : l^3 ≤ r/l*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith
  calc
    _ ≤ c*(l^3*b) := hf.trans (mul_le_mul_of_nonneg_left hi hc)
    _ ≤ c*(r/l*b*b) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh hb) hc
    _ = _ := by ring

def coeff (e t u : ℝ) : ℝ := 1-e-2*t^2-3*(1+e)*t-50/3*u

/-- Conditional scalar endgame for nonnormal perturbations. Inputs from
    the tracial argument: y = m₃(I+X) − 1, v = F₆(I+X), a = Re τX,
    l² = m₂(X), b = m₃(X), t = μ^(1/4), u = μ^(5/12). -/
theorem effective_gap {l b e t u a y v f2 f3 f4 f5 f6 : ℝ}
    (hl : 0 ≤ l) (hb : 0 ≤ b) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hr : l^3 ≤ t^2*b) (ha : -t^2*l ≤ a)
    (hy : 3*l^2 ≤ 2*y-6*a) (h3 : b-3*l^2 ≤ y-3*a)
    (hout : v ≤ 1+6*a+15*f2+20*f3+15*f4+6*f5+f6)
    (h2 : 3*f2 ≤ u*(3*l^2+b^2)) (hmid : 2*f3 ≤ f2+f4)
    (h4 : 3*f4 ≤ u*(3*l^2+b^2))
    (h5 : f5 ≤ e*l^2*b) (h6 : f6 ≤ e*b^2) :
    coeff e t u * (3*l^2+b^2) ≤ (1+y)^2-v := by
  obtain ⟨h1,_,hm⟩ := mixed hl ht hr
  have ha' := mul_le_mul_of_nonneg_right ha hb
  have hx := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  have hb' := mul_le_mul_of_nonneg_right h3 hb
  have h5' := mul_le_mul_of_nonneg_left hm he
  have hs : 0 ≤ e*l^2 := by positivity
  unfold coeff
  linarith [sq_nonneg (b-y)]

theorem explicit_gap {e t u : ℝ} (he : e ≤ 16/25)
    (ht : t ≤ 1/22) (ht' : 0 ≤ t) (hu : u ≤ 1/180)
    (hs : t^2 ≤ 1/512) : 1/32 < coeff e t u := by
  unfold coeff
  linarith [mul_le_mul_of_nonneg_right he ht']

theorem eighth_power {n : ℕ} (hn : 24 ≤ n) :
    ((2:ℝ)*2048^2/3125^2)^n ≤ (16/25)^8 := by
  calc
    _ ≤ ((2:ℝ)*2048^2/3125^2)^24 :=
       pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ ≤ _ := by norm_num

theorem support_numbers :
    (22:ℕ)^4 ≤ 2^18 ∧ (180:ℕ)^12 ≤ (2^18)^5 ∧ (512:ℕ)^2 = 2^18 := by norm_num
end Erasure
end

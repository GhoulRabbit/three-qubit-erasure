import ErasureProof.Fifth
open Filter Topology
namespace Erasure

/-- The tensor-copy and dimension-padding argument for an arbitrary prescribed
    sequence of logarithmic deficits.  'cost' is -log(trace), 'price' is
    -log(output moment). Both may use the same arbitrary base > 1. -/
theorem prescribed_deficits {ι : Type*}
    (cost price size : ι → ℝ) (a N b : ℕ → ℝ) (c : ℝ)
    (hc : IsGLB (Set.range (fun i => price i / cost i)) c)
    (hcost : ∀ i, 0 < cost i) (hprice : ∀ i, 0 ≤ price i)
    (hsize : ∀ i, 0 ≤ size i)
    (ha : Tendsto a atTop atTop)
    (hspace : Tendsto (fun j => N j / a j) atTop atTop)
    (hlo : ∀ j, c ≤ b j)
    (hpad : ∀ (i : ι) (j k : ℕ), (k:ℝ)*size i ≤ N j → a j ≤ (k:ℝ)*cost i →
      a j * b j ≤ (k:ℝ) * price i) :
    Tendsto b atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall
    (fun j => hx.trans_le (hlo j)), ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, price i / cost i < x := by
    by_contra! h
    apply (not_le_of_gt hx)
    apply hc.2
    rintro _ ⟨i,rfl⟩
    exact h i
  have hclose : Tendsto (fun j => price i / a j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha
  filter_upwards [ha.eventually (eventually_ge_atTop 1),
    hspace.eventually (eventually_ge_atTop (size i / cost i + size i)),
    hclose.eventually (gt_mem_nhds (sub_pos.mpr hi))] with j h1 hs he
  have hpos : 0 < a j := lt_of_lt_of_le zero_lt_one h1
  have hfit := (le_div_iff₀ hpos).mp hs
  let k := ⌈a j / cost i⌉₊
  have hk1 : a j ≤ (k:ℝ)*cost i := (div_le_iff₀ (hcost i)).mp (Nat.le_ceil _)
  have hk2 : (k:ℝ) ≤ a j / cost i + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (div_nonneg hpos.le (hcost i).le))
  have hk3 : (k:ℝ)*size i ≤ N j := by
    refine (mul_le_mul_of_nonneg_right hk2 (hsize i)).trans ?_
    have ht : a j / cost i * size i = size i / cost i * a j := by ring
    linarith [mul_le_mul_of_nonneg_left h1 (hsize i)]
  have hfinite := hpad i j k hk3 hk1
  have hub := hfinite.trans (mul_le_mul_of_nonneg_right hk2 (hprice i))
  have hident : (a j / cost i + 1)*price i =
              a j*(price i / cost i + price i / a j) := by
    rw [mul_add (a j), mul_div_cancel₀ _ hpos.ne']
    ring
  rw [hident] at hub
  have ht := le_of_mul_le_mul_left hub hpos
  change price i / a j < x - price i / cost i at he
  linarith

end Erasure

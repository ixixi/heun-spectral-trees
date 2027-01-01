module

public import HeunSpectralTrees.Spatial.Endpoints

@[expose] public section

/-! # Endpoint and truncation details for the spatial kernel -/

namespace HeunSpectralTrees.Spatial
open Set Filter
noncomputable section

theorem uniform_disk :
    TendstoUniformlyOn
      (fun m : ℕ => fun z : ℂ => ∑ n ∈ Finset.range m, (coeff n:ℂ)*z^(n+2))
      (fun z => ∑' n : ℕ, (coeff n:ℂ)*z^(n+2)) atTop (Metric.closedBall 0 1) := by
  refine tendstoUniformlyOn_tsum_nat (f := fun n z => (coeff n:ℂ)*z^(n+2))
    coeff_sum.summable ?_
  intro n z hz
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_pos n).le,norm_pow]
  exact mul_le_of_le_one_right (coeff_pos n).le (pow_le_one₀ (norm_nonneg _) (by simpa using hz))

theorem zero_width_closed {s : ℝ} (hs : s ∈ Icc 0 1) :
    across s 0 = 2-mean s-s*meanD s := by
  rcases hs.1.eq_or_lt with h|h
  · subst s
    norm_num [across,mode,response,mean_zero]
  exact zero_width h hs.2

theorem symmetric_error {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (hs : s ≤ 1) :
    |mean x-mean s-(poly0 x-poly0 s)| ≤ (s-x)/1000 := by
  let f := fun t => mean t - poly0 t - t/1000
  have hd (t : ℝ) : HasDerivAt f (meanD t-poly1 t - 1/1000) t :=
    ((meanDeriv t).sub (poly0_deriv t)).sub ((hasDerivAt_id' t).div_const _)
  have hm : AntitoneOn f (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => meanD t-poly1 t-1/1000)
      (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).hasDerivWithinAt
    · intro t ht
      linarith only [(abs_le.mp (meanD_error (interior_subset ht))).2]
  have h := hm (show x ∈ Icc 0 1 from ⟨hx,hxs.trans hs⟩)
    (show s ∈ Icc 0 1 from ⟨hx.trans hxs,hs⟩) hxs
  unfold f at h
  rw [abs_le]
  constructor <;> linarith [mean_minus_poly hx hxs hs]

def splitValue (g : ℝ → ℝ) (s t : ℝ) :=
  (g (s*t) - g s)/(1-t) + (g (s*(1-t)) - g s)/t

theorem split_error {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Ioo 0 1) :
    |splitValue mean s t-splitValue poly0 s t| ≤ 2*s/1000 := by
  have hv := sub_pos.mpr ht.2
  have hu : 1-t ≤ 1 := sub_le_self _ ht.1.le
  have h₁ := symmetric_error (mul_nonneg hs.1 ht.1.le) (mul_le_of_le_one_right hs.1 ht.2.le) hs.2
  have h₂ := symmetric_error (mul_nonneg hs.1 hv.le) (mul_le_of_le_one_right hs.1 hu) hs.2
  let δ := fun x => mean x-mean s-(poly0 x-poly0 s)
  rw [show splitValue mean s t-splitValue poly0 s t =
    δ (s*t)/(1-t)+δ (s*(1-t))/t by unfold splitValue δ;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos hv,abs_of_pos ht.1,show 2*s/1000=s/1000+s/1000 by ring]
  apply add_le_add
  · exact (div_le_iff₀ hv).mpr (h₁.trans (by linarith))
  exact (div_le_iff₀ ht.1).mpr (h₂.trans (by linarith))

end
end HeunSpectralTrees.Spatial

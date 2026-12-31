module

public import HeunSpectralTrees.Geometry.FlatLower

/-!
# From local metric bounds to estimates along paths
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial
open HeunSpectralTrees.Geometry
open scoped Interval

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {H : ℂ → ℝ} {v : ℝ → ℂ} {L : ℝ}

theorem path_bound (hL : 0 ≤ L) (hv : IntervalIntegrable v volume 0 L)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 L)
    (hc : ∀ s ∈ Icc 0 L, ContinuousAt H (position z v s))
    (hl : ∀ s ∈ Icc 0 L, ∀ᶠ y in 𝓝 (position z v s),
      dist (H (position z v s)) (H y) ≤ distanceTo k Q t (position z v s) {y}) :
    dist (H z) (H (position z v L)) ≤ ∫ s in (0:ℝ)..L, speed k Q t z v s := by
  let p := position z v
  let F := fun x : ℝ ↦ ∫ u in (0:ℝ)..x, speed k Q t z v u
  have hp := position_continuousOn z hL hv
  have hF : ContinuousOn F (Icc 0 L) := by
    rw [← uIcc_of_le hL]
    exact intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hH : ContinuousOn (fun x ↦ H (p x)) (Icc 0 L) :=
    fun x hx ↦ (hc x hx).comp_continuousWithinAt (hp x hx)
  let S := {x | dist (H z) (H (p x)) ≤ F x}
  have hS : IsClosed (S ∩ Icc 0 L) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hH)) hF
  have h₀ : (0:ℝ) ∈ S := by simp [S,F,p,position_zero]
  apply (hS.Icc_subset_of_forall_mem_nhdsWithin h₀ _) (right_mem_Icc.mpr hL)
  rintro x ⟨hx,hx₀,hxL⟩
  have hx' : x ∈ Icc 0 L := ⟨hx₀,hxL.le⟩
  have hn : Icc 0 L ∈ 𝓝[>] x :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hxL) (fun _ hy ↦ ⟨hx₀.trans hy.1.le,hy.2.le⟩)
  have ht : Tendsto p (𝓝[>] x) (𝓝 (p x)) :=
    (hp x hx').mono_left (nhdsWithin_le_of_mem hn)
  filter_upwards [ht.eventually (hl x hx'),Ioo_mem_nhdsGT hxL] with y hy hy'
  have h₁ : IntervalIntegrable (speed k Q t z v) volume 0 x := hf.mono_set (by
    rw [uIcc_of_le hx₀,uIcc_of_le hL]; exact Icc_subset_Icc le_rfl hxL.le)
  have h₂ : IntervalIntegrable (speed k Q t z v) volume x y := hf.mono_set (by
    rw [uIcc_of_le hy'.1.le,uIcc_of_le hL]; exact Icc_subset_Icc hx₀ hy'.2.le)
  have hh := hy.trans (distanceTo_le k Q t (subarc_cost hv hf hx₀ hy'.1.le hy'.2.le))
  exact (dist_triangle _ (H (p x)) _).trans ((add_le_add hx hh).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals h₁ h₂))

theorem path_bound_except (hL : 0 ≤ L) (hv : IntervalIntegrable v volume 0 L)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 L)
    (hc : ∀ s ∈ Icc 0 L, ContinuousAt H (position z v s))
    {T : Set ℂ} (hT : T.Finite)
    (hl : ∀ s ∈ Icc 0 L, position z v s ∉ T → ∀ᶠ y in 𝓝 (position z v s),
      dist (H (position z v s)) (H y) ≤ distanceTo k Q t (position z v s) {y}) :
    dist (H z) (H (position z v L)) ≤ ∫ s in (0:ℝ)..L, speed k Q t z v s := by
  induction T, hT using Set.Finite.induction_on generalizing H with
  | empty => exact path_bound hL hv hf hc (fun s hs ↦ hl s hs (notMem_empty _))
  | @insert x T _ _ ih =>
    let A := ∫ s in (0:ℝ)..L, speed k Q t z v s
    by_contra! hbad
    let ε := (dist (H z) (H (position z v L)) - A)/3
    have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
    let f := fun r : ℝ ↦ min (r+ε) (max (H x) (r-ε))
    have hf₁ : LipschitzWith 1 (fun r : ℝ ↦ r+ε) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      simp [Real.dist_eq]
    have hf₂ : LipschitzWith 1 (fun r : ℝ ↦ r-ε) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      simp [Real.dist_eq]
    have hfl : LipschitzWith 1 f := by
      simpa [f] using hf₁.min (hf₂.const_max (H x))
    have hbound (r : ℝ) : dist r (f r) ≤ ε := by
      rw [Real.dist_eq,abs_le]
      have h₁ : f r ≤ r+ε := min_le_left _ _
      have h₂ : r-ε ≤ f r := le_min (by linarith) (le_max_right _ _)
      constructor <;> linarith
    have h : dist (f (H z)) (f (H (position z v L))) ≤ A := by
      apply ih (H := f ∘ H) (fun s hs ↦ hfl.continuous.continuousAt.comp (hc s hs))
      intro s hs hne
      by_cases hx : position z v s = x
      · have hh : ContinuousAt H x := hx ▸ hc s hs
        rw [hx]
        filter_upwards [hh.eventually (ball_mem_nhds _ hε)] with y hy
        rw [Real.dist_eq,abs_lt] at hy
        have hxy : f (H y) = H x := by
          rw [show f (H y) = min (H y+ε) (max (H x) (H y-ε)) from rfl,
            max_eq_left (by linarith),min_eq_right (by linarith)]
        have hxx : f (H x) = H x := by
          simp [f,sub_le_self _ hε.le,le_add_of_nonneg_right hε.le]
        rw [Function.comp_apply,Function.comp_apply,hxy,hxx,dist_self]
        exact distanceTo_nonneg _ _ _ _ _
      filter_upwards [hl s hs (by simp [hx,hne])] with y hy
      exact (hfl.dist_le_mul _ _).trans (by simpa using hy)
    have h₁ := dist_triangle (H z) (f (H z)) (H (position z v L))
    have h₂ := dist_triangle (f (H z)) (f (H (position z v L))) (H (position z v L))
    have h₃ := hbound (H (position z v L))
    rw [dist_comm] at h₃
    change A < _ at hbad
    linarith [hbound (H z),show 3*ε = dist (H z) (H (position z v L)) - A by unfold ε; ring]

end HeunSpectralTrees.Selection

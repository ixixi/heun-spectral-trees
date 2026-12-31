module

public import HeunSpectralTrees.Geometry.HeightCost
public import HeunSpectralTrees.Geometry.Slices
import Mathlib.Tactic.Linarith

/-! # Crossing high levels of the cylindrical end -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z w : ℂ} {L H : ℝ}

/-- Beyond this threshold no point of the level or any higher one can
lie in the annulus where the radial formula need not be a smooth chart. -/
def IsHigh (k : ℕ) (Q : Polynomial ℂ) (t : ℂ) (L : ℝ) : Prop :=
  ∃ A, endRadius Q t ≤ A ∧
    (∀ x : ℂ, A ≤ ‖x‖ → HasEndChart (density k Q t) (endHeight k Q t) x) ∧
    ∀ x : ℂ, endRadius Q t ≤ ‖x‖ → ‖x‖ ≤ A → endHeight k Q t x < L

theorem eventually_isHigh (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) : ∀ᶠ L in atTop, IsHigh k Q t L := by
  obtain ⟨R,hR,hreg⟩ := end_chart hk hd hQ t
  obtain ⟨C,hC,hbound⟩ := endHeight_bound_all hk hd hQ t
  filter_upwards [eventually_gt_atTop (Real.log (R+1) + C)] with L hL
  refine ⟨R+1, hR.le.trans (le_add_of_nonneg_right zero_le_one),
    fun x hx => hreg x ((lt_add_one _).trans_le hx),fun x hx hxr => ?_⟩
  have hh := (abs_le.mp ((hbound x hx).trans
    (div_le_self hC.le ((one_le_endRadius Q t).trans hx)))).2
  linarith [Real.log_le_log (zero_lt_one.trans_le ((one_le_endRadius Q t).trans hx)) hxr]

/-- The last crossing is followed by a portion entirely in flat charts.
This statement concerns arbitrary continuous paths, including geodesics
obtained as compactness limits. -/
theorem IsHigh.crossing (hL : IsHigh k Q t L) (hLH : L ≤ H)
    {T : ℝ} (hT : 0 ≤ T) {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 T))
    (h₀ : p 0 = t ∨ p 0 ∈ highLevel k Q t L) (h₁ : p T ∈ highLevel k Q t H) :
    ∃ s ∈ Icc 0 T, p s ∈ highLevel k Q t L ∧
      ∀ x ∈ Icc s T, HasEndChart (density k Q t) (endHeight k Q t) (p x) := by
  obtain ⟨A,hA,hreg,hlo⟩ := hL
  have hlarge : A < ‖p T‖ := lt_of_not_ge fun h =>
    (hlo _ h₁.1 h).not_ge (hLH.trans_eq h₁.2.symm)
  have hbase : ∃ a ∈ Icc 0 T, endHeight k Q t (p a) ≤ L ∧
      ∀ x ∈ Icc a T, A ≤ ‖p x‖ := by
    let S := Icc 0 T ∩ (fun x => ‖p x‖) ⁻¹' Iic A
    by_cases hne : S.Nonempty
    · have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
        (hp.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
      obtain ⟨a, ⟨ha,ha'⟩,hle⟩ := hc.exists_isGreatest hne
      obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc ha.2
        (hp.norm.mono (Icc_subset_Icc ha.1 le_rfl)) ⟨ha',hlarge.le⟩
      have he : b = a := le_antisymm (hle ⟨⟨ha.1.trans hb.1,hb.2⟩,hb'.le⟩) hb.1
      subst b
      refine ⟨a,ha,(hlo _ (hA.trans_eq hb'.symm) hb'.le).le,fun x hx => ?_⟩
      rcases hx.1.eq_or_lt with rfl|hlt
      · exact hb'.ge
      · exact le_of_not_gt fun h => hlt.not_ge (hle ⟨⟨ha.1.trans hx.1,hx.2⟩,h.le⟩)
    · have ha (x) (hx : x ∈ Icc 0 T) : A ≤ ‖p x‖ := le_of_not_gt fun h =>
        hne ⟨x,hx,h.le⟩
      refine ⟨0,⟨le_rfl,hT⟩,?_,ha⟩
      rcases h₀ with he|he
      · have h := ha 0 ⟨le_rfl,hT⟩
        rw [he] at h
        unfold endRadius at hA
        linarith [sum_norm_nonneg Q.roots]
      · exact he.2.le
  obtain ⟨a,ha,hstart,hout⟩ := hbase
  have hcont : ContinuousOn (fun x => endHeight k Q t (p x)) (Icc a T) := by
    intro x hx
    exact (hreg _ (hout _ hx)).continuousAt.comp_continuousWithinAt
      (hp.mono (Icc_subset_Icc ha.1 le_rfl) x hx)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ha.2 hcont ⟨hstart,hLH.trans_eq h₁.2.symm⟩
  exact ⟨s,⟨ha.1.trans hs.1,hs.2⟩,⟨hA.trans (hout _ hs),he⟩,fun x hx =>
    hreg _ (hout _ ⟨hs.1.trans hx.1,hx.2⟩)⟩

theorem distanceTo_le_point (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z : ℂ) {S : Set ℂ} (hw : w ∈ S) :
    distanceTo k Q t z S ≤ distanceTo k Q t z {w} := by
  apply le_csInf (pathCosts_nonempty hk hd hm t z w)
  rintro u ⟨T,v,hT,hv,hfin,hf,he⟩
  exact distanceTo_le k Q t ⟨T,v,hT,hv,(mem_singleton_iff.mp hfin).symm ▸ hw,hf,he⟩

/-- Approaching a higher level from the tip or from the lower level
costs at least the price of entry plus the height difference. -/
theorem IsHigh.lower (hL : IsHigh k Q t L) (hLH : L ≤ H)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hz : z = t ∨ z ∈ highLevel k Q t L) (hw : w ∈ highLevel k Q t H) :
    distanceTo k Q t z (highLevel k Q t L) + (H-L) ≤ distanceTo k Q t z {w} := by
  apply le_csInf (pathCosts_nonempty hk hd hm t z w)
  rintro u ⟨T,v,hT,hv,hfin,hf,he⟩
  have hfinish : position z v T = w := mem_singleton_iff.mp hfin
  change IntervalIntegrable (speed k Q t z v) volume 0 T at hf
  obtain ⟨s,hs,hmid,hout⟩ := hL.crossing hLH hT (position_continuousOn z hT hv)
    (by rw [position_zero]; exact hz) (hfinish.symm ▸ hw)
  have hstart := subarc_cost hv hf le_rfl hs.1 hs.2
  rw [position_zero] at hstart
  have h₀ := (distanceTo_le_point hk hd hm t z hmid).trans (distanceTo_le k Q t hstart)
  have h₁ := height_le_cost hv hf hs.1 hs.2 le_rfl hout
  rw [hfinish, hw.2, hmid.2] at h₁
  have hi₀ := hf.mono_set (show [[(0:ℝ),s]] ⊆ [[(0:ℝ),T]] by
    rw [uIcc_of_le hs.1,uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hs.2)
  have hi₁ := hf.mono_set (show [[s,T]] ⊆ [[(0:ℝ),T]] by
    rw [uIcc_of_le hs.2,uIcc_of_le hT]; exact Icc_subset_Icc hs.1 le_rfl)
  exact (add_le_add h₀ h₁).trans_eq
    ((intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁).trans he.symm)

end HeunSpectralTrees.Geometry

module

public import HeunSpectralTrees.Selection.GlueVector
public import HeunSpectralTrees.Geometry.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The dilation field has one integration constant along each seam
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {U : Set ℂ} {a t z : ℂ} {G B F : ℂ → ℂ}
    {γ : ℝ → ℂ} {s : ℝ}

theorem seam_coordinate (hγ : IsShortestRay k Q t γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : 0 < s) :
    ∃ F : ℂ → ℂ, (∀ᶠ y in 𝓝 (γ s), flatBranch k Q t F y) ∧
      ∀ᶠ u in 𝓝 s, F (γ u) = u ∧ deriv F (γ u) * deriv γ u = 1 := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hd hm hs
  obtain ⟨P,h₀,hP⟩ := regular_coordinate hk ht hq
  have hflat := hP.mono (fun _ h ↦ h.1)
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hd hm hs hflat
  have hv₀ := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hvel := line_velocity hγ.2.1 hflat hline
  have hpow : v^k = 1 := by
    rw [← hvel.self_of_nhds.2,mul_pow,hP.self_of_nhds.2]
    exact hγ.phase_eq_one hk hd hQ hm hs
  let F := fun y ↦ P y / v + (s:ℂ)
  have ha : AnalyticAt ℂ P (γ s) := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hflat.mono fun _ hx ↦ by obtain ⟨_,_,d,hd',_⟩ := hx; exact hd'.differentiableAt)
  have he : ∀ᶠ y in 𝓝 (γ s), AnalyticAt ℂ F y ∧ deriv F y = deriv P y / v := by
    filter_upwards [ha.eventually_analyticAt] with y hy
    exact ⟨(hy.div analyticAt_const hv₀).add analyticAt_const,
      ((hy.differentiableAt.hasDerivAt.div_const v).add_const _).deriv⟩
  refine ⟨F,?_,?_⟩
  · filter_upwards [he,hP,continuousAt_id.eventually_ne ht,
      Q.continuous.continuousAt.eventually_ne hq] with y hy hy' hy₀ hy₁
    exact ⟨hy₀,hy₁,hy.1,by rw [hy.2,div_pow,hpow,div_one,hy'.2]⟩
  · filter_upwards [hvel,hline,hγ.2.1.continuousAt.eventually he] with u hu hu' hu''
    rw [h₀,sub_zero] at hu'
    exact ⟨by unfold F; rw [hu',mul_div_cancel_right₀ _ hv₀,Complex.ofReal_sub,sub_add_cancel],
      by rw [hu''.2,div_mul_eq_mul_div,hu.2,div_self hv₀]⟩

def innerTrace (U : Set ℂ) (D : ℂ → ℂ) (x : ℂ) := limUnder (𝓝[U] x) D

theorem innerTrace_eq {D : ℂ → ℂ} (hx : z ∈ closure U) (hc : ContinuousAt F z)
    (he : D =ᶠ[𝓝[U] z] F) : innerTrace U D z = F z := by
  have : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact (hc.continuousWithinAt (s := U) |>.tendsto.congr' he.symm).limUnder_eq

theorem SectorDevelopment.seam_local (h : SectorDevelopment k Q t a U B G)
    (hγ : IsShortestRay k Q t γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hx : ∀ s > 0, γ s ∈ closure U) (hp : ∀ s > 0, SidePatch U (γ s)) (hs : 0 < s) :
    ∃ c : ℂ, ∀ᶠ u in 𝓝 s,
      innerTrace U (tipField a B G) (γ u) / deriv γ u - (u:ℂ) = c := by
  obtain ⟨F,hF,he⟩ := seam_coordinate hγ hk hd hQ hm hs
  obtain ⟨c,hc⟩ := h.field_extension hk (hx s hs) (hp s hs) hF
  have hh := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hc)
  refine ⟨c,?_⟩
  filter_upwards [he,lt_mem_nhds hs,hγ.2.1.continuousAt.eventually hF,
    hγ.2.1.continuousAt.eventually hh] with u hu hu' huF hu''
  have ht := innerTrace_eq (F := fun z ↦ (F z + c) / deriv F z) (D := tipField a B G)
    (hx u hu') ((huF.2.2.1.continuousAt.add continuousAt_const).div
      huF.2.2.1.deriv.continuousAt (huF.nonzero hk))
    (eventually_nhdsWithin_iff.mpr hu'')
  rw [ht,hu.1,div_div,hu.2,div_one,add_sub_cancel_left]

theorem SectorDevelopment.seam (h : SectorDevelopment k Q t a U B G)
    (hγ : IsShortestRay k Q t γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hx : ∀ s > 0, γ s ∈ closure U) (hp : ∀ s > 0, SidePatch U (γ s)) :
    ∃ c : ℂ, ∀ u > 0, innerTrace U (tipField a B G) (γ u) / deriv γ u = (u:ℂ) + c := by
  let f := fun u ↦ innerTrace U (tipField a B G) (γ u) / deriv γ u - (u:ℂ)
  have hlocal (s : ℝ) (hs : 0 < s) : ∀ᶠ u in 𝓝 s, f u = f s := by
    obtain ⟨c,hc⟩ := h.seam_local hγ hk hd hQ hm hx hp hs
    exact hc.mono fun _ he ↦ he.trans hc.self_of_nhds.symm
  let S := {u : ℝ | f u = f 1}
  have hs : Ioi (0:ℝ) ⊆ interior S := by
    refine isPreconnected_Ioi.subset_of_closure_inter_subset isOpen_interior
      ⟨1,zero_lt_one,mem_interior_iff_mem_nhds.mpr (hlocal 1 zero_lt_one)⟩ ?_
    rintro u ⟨hu,hu'⟩
    obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp hu _ (hlocal u hu')
    have he : f u = f 1 := hw.symm.trans (show w ∈ S from interior_subset hw')
    exact mem_interior_iff_mem_nhds.mpr ((hlocal u hu').mono fun _ h ↦ h.trans he)
  refine ⟨f 1,fun u hu ↦ ?_⟩
  have he : f u = f 1 := show u ∈ S from interior_subset (hs hu)
  rw [← he,show f u = innerTrace U (tipField a B G) (γ u) / deriv γ u - (u:ℂ) from rfl,
    add_sub_cancel]

end HeunSpectralTrees.Selection

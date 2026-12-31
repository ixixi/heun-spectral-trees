module

public import HeunSpectralTrees.Selection.SectorBoundary
public import HeunSpectralTrees.Geometry.Transport
public import HeunSpectralTrees.Geometry.FlatUpper

/-!
# A straight coordinate for the complement at a regular point of the graph
-/

@[expose] public section

open Polynomial Filter Topology Metric Set Complex
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ι : Type*} [Finite ι]
  {Γ : ι → ℝ → ℂ} {s : ℝ} {i : ι}

theorem avoid_other_rays (hγ : ∀ j, IsShortestRay k Q t (Γ j))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    ∀ᶠ z in 𝓝 (Γ i s), ∀ j, j ≠ i → z ∉ range (Γ j) := by
  rw [eventually_all]
  intro j
  by_cases hj : j = i
  · exact .of_forall fun _ h ↦ False.elim (h hj)
  have hn : Γ i s ∉ range (Γ j) := by
    rintro ⟨r,hr⟩
    rcases le_or_gt r 0 with h|h
    · rw [(hγ j).1 r h] at hr
      exact ((hγ i).regular hk hd hm hs).1 hr.symm
    exact hj (hinj ((hγ j).eq_of_meeting (hγ i) hk hd hm h hs hr))
  filter_upwards [(closed_ray (hγ j) hk hd hQ hm).isOpen_compl.mem_nhds hn] with z hz
  exact fun _ ↦ hz

theorem straight_complement (hγ : ∀ j, IsShortestRay k Q t (Γ j))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    ∃ F : ℂ → ℂ, F (Γ i s) = 0 ∧ AnalyticAt ℂ F (Γ i s) ∧ deriv F (Γ i s) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (Γ i s), (F z).im ≠ 0 ↔ z ∈ rayComplement Γ := by
  have h := hγ i
  obtain ⟨ht,hq⟩ := h.regular hk hd hm hs
  obtain ⟨P,h₀,hP⟩ := regular_coordinate hk ht hq
  have hflat := hP.mono fun _ hx ↦ hx.1
  obtain ⟨v,hv,hline⟩ := h.local_line hk hd hm hs hflat
  have hv₀ := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  let F := fun z ↦ P z/v
  have ha : AnalyticAt ℂ P (Γ i s) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (hflat.mono fun z hz ↦ by
      obtain ⟨_,_,d,hd',_⟩ := hz
      exact hd'.differentiableAt)
  have hF : AnalyticAt ℂ F (Γ i s) := ha.div analyticAt_const hv₀
  have hF₀ : F (Γ i s) = 0 := by simp [F,h₀]
  have hn : deriv F (Γ i s) ≠ 0 := by
    obtain ⟨hp,_,d,hd',he⟩ := hflat.self_of_nhds
    rw [show deriv F (Γ i s) = d/v from (hd'.div_const v).deriv]
    exact div_ne_zero (norm_pos_iff.mp (hp.trans_eq he.symm)) hv₀
  have hl : ∀ᶠ u in 𝓝 s, F (Γ i u) = ((u-s:ℝ) : ℂ) := by
    filter_upwards [hline] with u hu
    rw [h₀,sub_zero] at hu
    exact (div_eq_iff hv₀).mpr hu
  let C := fun z ↦ distanceTo k Q t t {z}
  have hC : Continuous C := (continuous_distanceTo hk hd hm t).comp
    (continuous_const.prodMk continuous_id)
  have hct := hC.tendsto (Γ i s)
  rw [show C (Γ i s) = s from h.time hs.le] at hct
  have hst : Tendsto (fun z ↦ s+(F z).re) (𝓝 (Γ i s)) (𝓝 s) := by
    simpa only [hF₀,zero_re,add_zero,Function.comp_apply] using
      (continuous_re.continuousAt.tendsto.comp hF.continuousAt.tendsto).const_add s
  have hG := hF.hasStrictDerivAt.eventually_left_inverse hn
  have ht' := (h.2.1.tendsto s).comp hst
  refine ⟨F,hF₀,hF,hn,?_⟩
  filter_upwards [avoid_other_rays (i := i) hγ hinj hk hd hQ hm hs,
    hct.eventually hl,hst.eventually hl,continuousAt_id.eventually_ne ht,
    hG,ht'.eventually hG] with z hother h₁ h₂ hne h₃ h₄
  constructor
  · intro hz j
    by_cases hj : j = i
    · subst j
      rintro ⟨r,rfl⟩
      rcases le_or_gt r 0 with hr|hr
      · exact hne (h.1 r hr)
      rw [show C (Γ i r) = r from h.time hr.le] at h₁
      exact hz (by rw [h₁,ofReal_im])
    exact hother j hj
  · intro hz hzero
    have he : F (Γ i (s+(F z).re)) = F z := by
      rw [h₂,add_sub_cancel_left]
      exact Complex.ext rfl hzero.symm
    dsimp only [Function.comp_apply] at h₄
    rw [he,h₃] at h₄
    exact hz i ⟨_,h₄.symm⟩

end HeunSpectralTrees.Selection

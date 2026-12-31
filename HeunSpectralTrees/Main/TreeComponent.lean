module

public import HeunSpectralTrees.Main.TreeTest
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected

/-! # Unboundedness of components detected by a primitive along the boundary -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Set Filter Metric Complex
open scoped Topology
variable {x : ℂ} {T U V : Set ℂ} {F : ℂ → ℂ}

theorem cutoff_for_boundary (hv : IsOpen V) (hb : Bornology.IsBounded V)
    (hx : x ∈ V) (hu : IsOpen U) (hk : closure V \ U ⊆ V) :
    ∃ p : ℂ → ℝ, HasCompactSupport p ∧ ContDiff ℝ 2 p ∧ p x = 1 ∧
      tsupport (fderiv ℝ p) ⊆ U := by
  have hc := hb.isCompact_closure
  have hc' := (hc.diff hu).insert x
  obtain ⟨W,ho,hs,hw⟩ := hc'.exists_isOpen_closure_subset
    (hv.mem_nhdsSet.mpr (insert_subset hx hk))
  obtain ⟨p,hp,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 2) hv isClosed_closure hw
  have hts : tsupport p = closure V := by rw [tsupport,he]
  refine ⟨p,?_,hp,(h₁ x).mp (subset_closure (hs (mem_insert _ _))),?_⟩
  · rwa [HasCompactSupport,hts]
  intro z hz
  have hz' := tsupport_fderiv_subset ℝ hz
  rw [hts] at hz'
  by_contra hn
  have hm := hs (mem_insert_of_mem x (show z ∈ closure V \ U from ⟨hz',hn⟩))
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [ho.mem_nhds hm] with w h
  apply (hasFDerivAt_zero_of_eventually_const 1 ?_).fderiv
  filter_upwards [ho.mem_nhds h] with y hy
  exact (h₁ y).mp (subset_closure hy)

theorem component_unbounded (ht : IsClosed T) (hx : x ∈ Tᶜ)
    (hu : IsOpen U) (hs : T ⊆ U)
    (hf : ∀ z ∈ U, AnalyticAt ℂ F z ∧ deriv F z = 1/(z-x)) :
    ¬Bornology.IsBounded (connectedComponentIn Tᶜ x) := by
  intro hb
  let V := connectedComponentIn Tᶜ x
  have hV : V ⊆ Tᶜ := connectedComponentIn_subset _ _
  have hx' : x ∈ V := mem_connectedComponentIn hx
  have hk : closure V \ U ⊆ V := by
    have hpre : IsPreconnected (closure V ∩ Tᶜ) :=
      (isPreconnected_connectedComponentIn (F := Tᶜ) (x := x)).subset_closure
        (subset_inter subset_closure hV) inter_subset_left
    exact fun z hz ↦ hpre.subset_connectedComponentIn ⟨subset_closure hx',hx⟩ inter_subset_right
      ⟨hz.1,fun h ↦ hz.2 (hs h)⟩
  obtain ⟨p,hc,hp,h₁,hd⟩ := cutoff_for_boundary ht.isOpen_compl.connectedComponentIn hb hx' hu hk
  exact primitive_obstruction hc hp h₁ (fun z hz ↦ hf z (hd hz))

theorem complement_of_primitives (ht : IsCompact T)
    (h : ∀ x ∈ Tᶜ, ∃ (F : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ T ⊆ U ∧
      ∀ z ∈ U, AnalyticAt ℂ F z ∧ deriv F z = 1/(z-x)) :
    IsPreconnected Tᶜ := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨R,hR⟩ := ht.isBounded.exists_norm_le
  obtain ⟨r,hr⟩ := exists_gt (max R (max ‖x‖ ‖y‖))
  simp only [max_lt_iff] at hr
  have hs : sphere (0:ℂ) r ⊆ Tᶜ := by
    intro z hz ha
    rw [mem_sphere_zero_iff_norm] at hz
    exact hr.1.not_ge (hz ▸ hR _ ha)
  have hp := isPreconnected_sphere (by simp) (0:ℂ) r
  have he (z : ℂ) (hz : z ∈ Tᶜ) (hz' : ‖z‖ < r) :
      sphere (0:ℂ) r ⊆ connectedComponentIn Tᶜ z := by
    obtain ⟨F,U,ho,hU,hF⟩ := h z hz
    have hn := component_unbounded ht.isClosed hz ho hU hF
    rw [isBounded_iff_forall_norm_le] at hn
    push Not at hn
    obtain ⟨w,hw,hw'⟩ := hn r
    obtain ⟨q,hq,hq'⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hz) hw continuous_norm.continuousOn
      (show r ∈ Icc ‖z‖ ‖w‖ from ⟨hz'.le,hw'.le⟩)
    rw [connectedComponentIn_eq hq]
    exact hp.subset_connectedComponentIn (mem_sphere_zero_iff_norm.mpr hq') hs
  have hr' : (r : ℂ) ∈ sphere (0:ℂ) r := by
    rw [mem_sphere_zero_iff_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((norm_nonneg _).trans hr.2.1.le)]
  refine ⟨_,connectedComponentIn_subset _ x,mem_connectedComponentIn hx,?_,
    isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq (he x hx hr.2.1 hr'),← connectedComponentIn_eq (he y hy hr.2.2 hr')]
  exact mem_connectedComponentIn hy

end HeunSpectralTrees.Planar

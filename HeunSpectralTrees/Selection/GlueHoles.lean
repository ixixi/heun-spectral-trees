module

public import HeunSpectralTrees.Selection.GlueCutoff
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Vanishing of a locally constant potential outside a compact contour
-/

@[expose] public noncomputable section

open Filter Topology Set Metric Bornology

namespace HeunSpectralTrees.Selection

def NoHoles (U : Set ℂ) : Prop :=
  ∀ S : Set ℂ, IsCompact S → S ⊆ Uᶜ →
    (∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ Uᶜ → y ∈ S) → S = ∅

variable {K U : Set ℂ} {F : ℂ → ℂ}

theorem exterior_zero (hk : IsCompact K)
    (hd : ∀ z ∉ K, HasDerivAt F 0 z) (ht : Tendsto F (cobounded ℂ) (𝓝 0))
    {x : ℂ} (hx : x ∉ K) (hn : ¬ IsBounded (connectedComponentIn Kᶜ x)) :
    x ∉ tsupport F := by
  let D := connectedComponentIn Kᶜ x
  have ho : IsOpen D := hk.isClosed.isOpen_compl.connectedComponentIn
  have hh (y : ℂ) (hy : y ∈ D) := hd y (connectedComponentIn_subset _ _ hy)
  have hx' : x ∈ D := mem_connectedComponentIn hx
  have he (y : ℂ) (hy : y ∈ D) : F y = F x :=
    ho.is_const_of_deriv_eq_zero isPreconnected_connectedComponentIn
      (show DifferentiableOn ℂ F D from fun z hz ↦
        (hh z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (hh z hz).deriv) hy hx'
  have hz : F x = 0 := by
    by_contra h
    apply hn
    rw [isBounded_def]
    filter_upwards [ht.eventually_ne (Ne.symm h)] with y hy
    exact fun hym ↦ hy (he y hym)
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [ho.mem_nhds hx'] with y hy
  exact (he y hy).trans hz

theorem far_component (hk : IsCompact K) :
    ∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → x ∉ K ∧ ¬ IsBounded (connectedComponentIn Kᶜ x) := by
  obtain ⟨R,hR,h⟩ := hk.isBounded.exists_pos_norm_le
  refine ⟨R,?_⟩
  intro x hx
  let f := fun s : ℝ ↦ s • x
  have hn : 0 < ‖x‖ := hR.trans hx
  have he (s : ℝ) (hs : 1 ≤ s) : ‖f s‖ = s*‖x‖ := by
    rw [show f s = s • x from rfl,norm_smul,Real.norm_of_nonneg (zero_le_one.trans hs)]
  have hh : f '' Ici 1 ⊆ Kᶜ := by
    rintro _ ⟨s,hs,rfl⟩ hc
    have hz : ‖x‖ ≤ ‖f s‖ := by rw [he _ hs]; exact le_mul_of_one_le_left hn.le hs
    exact hx.not_ge (hz.trans (h _ hc))
  have hc : IsPreconnected (f '' Ici 1) := isPreconnected_Ici.image f
    (show Continuous f from continuous_id.smul continuous_const).continuousOn
  have hx' : x ∈ f '' Ici 1 := ⟨1,le_rfl,one_smul _ _⟩
  refine ⟨hh hx',?_⟩
  intro hb
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_gt_atTop (M/‖x‖))).exists
  have hm := hM _ (hc.subset_connectedComponentIn hx' hh (mem_image_of_mem f hs))
  rw [he s hs] at hm
  exact (div_lt_iff₀ hn |>.mp hs').not_ge hm

theorem noHoles_of_unbounded
    (h : ∀ x ∉ U, ∃ T ⊆ Uᶜ, x ∈ T ∧ IsPreconnected T ∧ ∀ R : ℝ, ∃ z ∈ T, R < ‖z‖) :
    NoHoles U := by
  intro S hc hs ho
  by_contra he
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨T,hT,hx',ht,hb⟩ := h x (hs hx)
  let V := interior (S ∪ U)
  have hV : S ⊆ V := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho z hz] with y hy
    exact or_iff_not_imp_right.mpr hy
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨z,hz,hz'⟩ := hb R
  have hn : z ∈ Sᶜ := fun h' ↦ hz'.not_ge (hR _ h')
  obtain ⟨y,hy,hy',hy''⟩ := ht V Sᶜ isOpen_interior hc.isClosed.isOpen_compl
    (fun w _ ↦ or_iff_not_imp_right.mpr fun hw ↦ hV (not_not.mp hw))
    ⟨x,hx',hV hx⟩ ⟨z,hz,hn⟩
  exact hy'' ((interior_subset (s := S ∪ U) hy').resolve_right (hT hy))

theorem NoHoles.preimage {P : ℂ → ℂ} (hu : NoHoles U) (hc : Continuous P)
    (ho : ∀ z, P z ∉ U → Filter.map P (𝓝 z) = 𝓝 (P z)) : NoHoles (P ⁻¹' U) := by
  intro S hk hs h
  have he : P '' S = ∅ := by
    apply hu _ (hk.image hc)
    · rintro _ ⟨z,hz,rfl⟩
      exact hs hz
    rintro _ ⟨z,hz,rfl⟩
    rw [← ho z (hs hz)]
    apply eventually_map.mpr
    filter_upwards [h z hz] with w hw hw'
    exact mem_image_of_mem _ (hw hw')
  exact image_eq_empty.mp he

theorem contour_support (hk : IsCompact K) (hs : K ⊆ U) (hU : IsOpen U) (hu : NoHoles U)
    (hd : ∀ z ∉ K, HasDerivAt F 0 z) (ht : Tendsto F (cobounded ℂ) (𝓝 0)) :
    HasCompactSupport F ∧ tsupport F ⊆ U := by
  obtain ⟨R,hR⟩ := far_component hk
  have hc : HasCompactSupport F := by
    refine (isCompact_closedBall (0:ℂ) R).of_isClosed_subset (isClosed_tsupport _) ?_
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h ↦ exterior_zero hk hd ht (hR x h).1 (hR x h).2 hx
  refine ⟨hc,?_⟩
  have hsub : tsupport F ∩ Uᶜ = ∅ := by
    apply hu _ (hc.isCompact.inter_right hU.isClosed_compl) inter_subset_right
    rintro x ⟨hx,hx'⟩
    have hxK : x ∉ K := fun h ↦ hx' (hs h)
    have ho : IsOpen (connectedComponentIn Kᶜ x) := hk.isClosed.isOpen_compl.connectedComponentIn
    have hloc : ∀ᶠ y in 𝓝 x, F y = F x := by
      filter_upwards [ho.mem_nhds (mem_connectedComponentIn hxK)] with y hy
      have hh (u) (hu : u ∈ connectedComponentIn Kᶜ x) :=
        hd u (connectedComponentIn_subset _ _ hu)
      exact ho.is_const_of_deriv_eq_zero isPreconnected_connectedComponentIn
        (fun u hu ↦ (hh u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hh u hu).deriv) hy (mem_connectedComponentIn hxK)
    have hn : F x ≠ 0 := fun h ↦
      notMem_tsupport_iff_eventuallyEq.mpr (hloc.mono fun _ e ↦ e.trans h) hx
    filter_upwards [hloc] with y hy hy'
    exact ⟨subset_tsupport _ (hy.trans_ne hn),hy'⟩
  intro z hz
  by_contra h
  exact (notMem_empty z) (hsub ▸ (show z ∈ tsupport F ∩ Uᶜ from ⟨hz,h⟩))

end HeunSpectralTrees.Selection

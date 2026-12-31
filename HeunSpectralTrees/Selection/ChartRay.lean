module

public import HeunSpectralTrees.Selection.ChartGlobal

/-!
# Calibrated rays from an arbitrary starting point
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {μ : ProbabilityMeasure ℂ}

theorem auxiliary_segment (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (x : ℂ) (R : ℝ) :
    ∃ γ : ℝ → ℂ, (∀ s, distanceTo k Q t x {γ s} ≤ max 0 s) ∧
      (∀ s ≤ 0, γ s = x) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ R → distanceTo k Q t (γ u) {γ v} = v-u) ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ R → auxiliaryPotential μ (γ s) = auxiliaryPotential μ x+s := by
  let L := max 0 R
  have hL : 0 ≤ L := le_max_left _ _
  obtain ⟨y,hy,hV⟩ := auxiliary_ascent hk hd hQ hm hs he x hL
  obtain ⟨p,_,hx',hy',hdist⟩ := geodesic_between hk hd hQ hm t x y hy.symm hL
  let i := Set.projIcc 0 L hL
  have hi (s : ℝ) : (i s).val = max 0 (min L s) := rfl
  have hi' (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ R) : (i s).val = s := by
    rw [hi,min_eq_right (hs'.trans (le_max_right _ _)),max_eq_right hs]
  refine ⟨p ∘ i,fun s ↦ ?_,fun s hs ↦ ?_,fun u v hu huv hv ↦ ?_,fun s h h' ↦ ?_⟩
  · simp only [Function.comp_apply,← hx',hdist,sub_zero,abs_of_nonneg (i s).property.1]
    rw [hi]
    exact max_le_max le_rfl (min_le_right _ _)
  · have h : i s = ⟨0,le_rfl,hL⟩ := Subtype.ext (by
      rw [hi,max_eq_left ((min_le_right _ _).trans hs)])
    rw [Function.comp_apply,h,hx']
  · rw [Function.comp_apply,Function.comp_apply,hdist,hi' v (hu.trans huv) hv,
      hi' u hu (huv.trans hv),abs_of_nonneg (sub_nonneg.mpr huv)]
  · have h₁ := auxiliaryPotential_diff hk hd hm hs he x (p (i s))
    have h₂ := auxiliaryPotential_diff hk hd hm hs he (p (i s)) y
    have hdx := hdist ⟨0,le_rfl,hL⟩ (i s)
    have hdy := hdist (i s) ⟨L,hL,le_rfl⟩
    simp only [hx',hi' s h h',sub_zero,abs_of_nonneg h] at hdx
    have hsl : s ≤ L := h'.trans (le_max_right _ _)
    simp only [hy',hi' s h h',abs_of_nonneg (sub_nonneg.mpr hsl)] at hdy
    rw [Function.comp_apply]
    linarith

theorem auxiliary_ray (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (x : ℂ) :
    ∃ γ : ℝ → ℂ, (∀ s ≤ 0, γ s = x) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → distanceTo k Q t (γ u) {γ v} = v-u) ∧
      ∀ s : ℝ, 0 ≤ s → auxiliaryPotential μ (γ s) = auxiliaryPotential μ x+s := by
  let S := fun R : ℝ ↦ {γ : ℝ → ℂ |
    (∀ s, distanceTo k Q t x {γ s} ≤ max 0 s) ∧
      (∀ s ≤ 0, γ s = x) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ R → distanceTo k Q t (γ u) {γ v} = v-u) ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ R → auxiliaryPotential μ (γ s) = auxiliaryPotential μ x+s}
  have hdist {f g : (ℝ → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p ↦ distanceTo k Q t (f p) {g p}) :=
    (continuous_distanceTo hk hd hm t).comp (hf.prodMk hg)
  have hC := continuous_auxiliaryPotential hk hd hm hs he
  have hclosed (R : ℝ) : IsClosed (S R) := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun s ↦ ?_) (IsClosed.inter
      (isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ ?_) (IsClosed.inter
      (isClosed_iInter fun r ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_)
      (isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_)))
    · exact isClosed_le (hdist continuous_const (continuous_apply s)) continuous_const
    · exact isClosed_eq (continuous_apply s) continuous_const
    · exact isClosed_eq (hdist (continuous_apply r) (continuous_apply s)) continuous_const
    · exact isClosed_eq (hC.comp (continuous_apply s)) continuous_const
  have hcompact (R : ℝ) : IsCompact (S R) := by
    apply (isCompact_univ_pi (fun s : ℝ ↦
      compact_metric_ball hk hd hQ hm t x (max 0 s))).of_isClosed_subset (hclosed R)
    exact fun _ hp s _ ↦ hp.1 s
  have hne (R : ℝ) : (S R).Nonempty := auxiliary_segment hk hd hQ hm hs he x R
  have hmono : Antitone S := fun _ _ h _ hp ↦ ⟨hp.1,hp.2.1,
    fun r s hr hrs hs ↦ hp.2.2.1 r s hr hrs (hs.trans h),
    fun r hr hr' ↦ hp.2.2.2 r hr (hr'.trans h)⟩
  obtain ⟨γ,hγ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hmono.directed_ge hne hcompact hclosed
  have hall := mem_iInter.mp hγ
  exact ⟨γ,(hall 0).2.1,fun r s hr hrs ↦ (hall s).2.2.1 r s hr hrs le_rfl,
    fun s hs ↦ (hall s).2.2.2 s hs le_rfl⟩

end HeunSpectralTrees.Selection

module

public import HeunSpectralTrees.Periods.Separated
import Mathlib.Tactic.Linarith

/-! # A nonempty open edge cannot be recovered by the real-part test -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial Filter Set Complex MeasureTheory Metric
open scoped Topology

variable {Q : ℂ[X]} {E : Set ℂ} {t : ℂ}

theorem regular_edge_uncountable (hd : Q.natDegree = 4) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < 3) (ht : ordinaryPoint 3 Q t)
    (ho : ∀ᶠ z in 𝓝 t, z ∈ spectralTree 3 Q → z ∈ E) :
    ¬ E.Countable := by
  obtain ⟨γ,δ,h⟩ := pair_exists (by decide) hd hQ hm ht
  obtain ⟨A,B,hb⟩ := two_branches (by decide) hd hQ hm h
  obtain ⟨w,h₀,hw,hl,_⟩ := regular_action_chart hb.left hb.right hb.different
  let f := fun z => (actionChart A B t z).im
  have ht₀ : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun s : ℝ => (s:ℂ)*I) 0 by fun_prop).tendsto
  have htw : Tendsto (edgeCurve w) (𝓝 0) (𝓝 t) :=
    (show Tendsto w (𝓝 0) (𝓝 t) by rw [← h₀]; exact hw.continuousAt).comp ht₀
  have hs : f '' E ∈ 𝓝 (0:ℝ) := by
    filter_upwards [ht₀.eventually hl,htw.eventually ho,htw.eventually hb.tie,
      htw.eventually (tree_near_regular (k := 3) h.regular)] with s h₁ h₂ h₃ h₄
    have he : actionChart A B t (edgeCurve w s) = s*I := h₁
    refine ⟨edgeCurve w s,h₂ (h₄.mpr (h₃.mpr ?_)),by simp [f,he]⟩
    have hr := congrArg Complex.re he
    simpa [actionChart,hb.equal,sub_eq_zero] using hr
  intro hc
  exact (Measure.measure_pos_of_mem_nhds volume hs).ne' ((hc.image f).measure_zero volume)

theorem unit_avoid_countable (h : E.Countable) : ∃ b : ℂ, ‖b‖ = 1 ∧ b ∉ E := by
  have hn : ¬ ball (0:ℝ) 1 ⊆ Complex.re '' E := by
    intro hl
    exact (Measure.measure_pos_of_mem_nhds volume (ball_mem_nhds (0:ℝ) zero_lt_one)).ne'
      (((h.image _).mono hl).measure_zero volume)
  obtain ⟨x,hx,he⟩ := not_subset.mp hn
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt] at hx
  let b : ℂ := ⟨x,Real.sqrt (1-x^2)⟩
  have hb : ‖b‖^2 = 1 := by
    rw [Complex.sq_norm,normSq_apply]
    change x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2) = 1
    rw [← sq (Real.sqrt _),Real.sq_sqrt (by nlinarith [hx.1,hx.2])]
    ring
  exact ⟨b,by nlinarith [norm_nonneg b],fun h' => he ⟨b,h',rfl⟩⟩

theorem rotation_misses_edge (hd : Q.natDegree = 4) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < 3)
    (he : ∀ z ∈ E, ordinaryPoint 3 Q z) (ht : t ∈ E)
    (ho : ∀ᶠ z in 𝓝 t, z ∈ spectralTree 3 Q → z ∈ E) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ (b * ·) '' E ⊆ spectralTree 3 (Q.scaleRoots b) ∧
      (rotationLocus 3 Q b E).Countable ∧ ¬ (b * ·) '' E ⊆ rotationLocus 3 Q b E := by
  obtain ⟨D,hD,h⟩ := rotation_on_edge hd hQ hm he
  obtain ⟨b,hb,hb'⟩ := unit_avoid_countable hD
  obtain ⟨hs,hr⟩ := h _ hb hb'
  refine ⟨b,hb,hs,hr,fun h' => regular_edge_uncountable hd hQ hm (he _ ht) ho ?_⟩
  have hne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  refine (hr.image (fun z : ℂ => b⁻¹*z)).mono ?_
  intro z hz
  exact
    ⟨b*z,h' ⟨z,hz,rfl⟩,inv_mul_cancel_left₀ hne _⟩

end HeunSpectralTrees.Periods

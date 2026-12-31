module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith

/-!
# The exceptional set of a finite maximum

A maximum with two different active derivatives is not differentiable there.
Rademacher's theorem thus suffices for the area-zero assertion.
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory
open scoped NNReal

namespace HeunSpectralTrees.Selection

variable {H f g : ℂ → ℝ} {x : ℂ}

/-- A local upper envelope of finitely many real analytic functions. -/
def FiniteEnvelopeAt (H : ℂ → ℝ) (x : ℂ) : Prop :=
  ∃ (n : ℕ) (F : Fin n → ℂ → ℝ), (∀ i, AnalyticAt ℝ (F i) x) ∧
    ∀ᶠ y in 𝓝 x, IsGreatest (Set.range fun i ↦ F i y) (H y)

/-- Two branches touch the envelope with different derivatives. -/
def DistinctActiveAt (H : ℂ → ℝ) (x : ℂ) : Prop :=
  ∃ f g : ℂ → ℝ, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧
    f x = H x ∧ g x = H x ∧ (∀ᶠ y in 𝓝 x, f y ≤ H y ∧ g y ≤ H y) ∧
    fderiv ℝ f x ≠ fderiv ℝ g x

theorem active_fderiv_eq (hd : DifferentiableAt ℝ H x) (hf : DifferentiableAt ℝ f x)
    (he : f x = H x) (hle : ∀ᶠ y in 𝓝 x, f y ≤ H y) :
    fderiv ℝ H x = fderiv ℝ f x := by
  have hmin : IsLocalMin (H - f) x := by
    filter_upwards [hle] with y hy
    simpa only [Pi.sub_apply, he, sub_self] using! (sub_nonneg.mpr hy)
  exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub hf.hasFDerivAt))

theorem DistinctActiveAt.not_differentiable (h : DistinctActiveAt H x) :
    ¬ DifferentiableAt ℝ H x := by
  obtain ⟨f,g,hf,hg,he,he',hl,hn⟩ := h
  exact fun hd ↦ hn ((active_fderiv_eq hd hf he (hl.mono fun _ hy ↦ hy.1)).symm.trans
    (active_fderiv_eq hd hg he' (hl.mono fun _ hy ↦ hy.2)))

theorem FiniteEnvelopeAt.local_lipschitz (h : FiniteEnvelopeAt H x) :
    ∃ (K : ℝ≥0) (s : Set ℂ), s ∈ 𝓝 x ∧ LipschitzOnWith K H s := by
  obtain ⟨n,F,ha,he⟩ := h
  choose C S hs hL using fun i ↦ (ha i).hasStrictFDerivAt.exists_lipschitzOnWith
  let K := Finset.univ.sup C
  let s := {y | IsGreatest (Set.range fun i ↦ F i y) (H y) ∧ ∀ i, y ∈ S i}
  have hs' : s ∈ 𝓝 x := he.and (eventually_all.mpr hs)
  have hle (y : ℂ) (hy : y ∈ s) (z : ℂ) (hz : z ∈ s) :
      H y - H z ≤ K * dist y z := by
    obtain ⟨i,hi⟩ := hy.1.1
    change F i y = H y at hi
    have hk : C i ≤ K := Finset.le_sup (Finset.mem_univ _)
    have ht := ((hL i).weaken hk).dist_le_mul y (hy.2 i) z (hz.2 i)
    rw [Real.dist_eq, hi] at ht
    exact (sub_le_sub_left (hz.1.2 (show F i z ∈ Set.range fun j ↦ F j z from ⟨i,rfl⟩))
      (H y)).trans ((le_abs_self _).trans ht)
  refine ⟨K,s,hs', LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by have hzy := hle z hz y hy; rw [dist_comm] at hzy; linarith, hle y hy z hz⟩

theorem FiniteEnvelopeAt.continuousAt (h : FiniteEnvelopeAt H x) : ContinuousAt H x := by
  obtain ⟨_,_,hs,hL⟩ := h.local_lipschitz
  exact (hL.continuousOn x (mem_of_mem_nhds hs)).continuousAt hs

theorem ae_differentiable_envelopes (H : ℂ → ℝ) :
    ∀ᵐ x ∂volume, FiniteEnvelopeAt H x → DifferentiableAt ℝ H x := by
  let X := {x : ℂ | FiniteEnvelopeAt H x}
  choose K S hs hL using fun x : X ↦ x.property.local_lipschitz
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : X ↦ interior (S a)) (fun _ ↦ isOpen_interior)
  have hdiff : ∀ᵐ x ∂volume, ∀ a ∈ T, x ∈ S a → DifferentiableWithinAt ℝ H (S a) x :=
    (ae_ball_iff hT).mpr fun a _ ↦ (hL a).ae_differentiableWithinAt_of_mem
  filter_upwards [hdiff] with x hx he'
  have hm : x ∈ ⋃ a ∈ T, interior (S a) := by
    rw [he]
    exact Set.mem_iUnion.mpr ⟨⟨x,he'⟩,mem_interior_iff_mem_nhds.mpr (hs ⟨x,he'⟩)⟩
  obtain ⟨a,ha,hx'⟩ := Set.mem_iUnion₂.mp hm
  exact (hx a ha (interior_subset hx')).differentiableAt (mem_interior_iff_mem_nhds.mp hx')

theorem ae_no_distinct_active (H : ℂ → ℝ) :
    ∀ᵐ x ∂volume, FiniteEnvelopeAt H x → ¬ DistinctActiveAt H x := by
  filter_upwards [ae_differentiable_envelopes H] with x hx he ha
  exact ha.not_differentiable (hx he)

end HeunSpectralTrees.Selection

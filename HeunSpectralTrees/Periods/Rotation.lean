module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rotation of a countable family of analytic periods

An index may encode both an analytic chart and an integral cycle. The
exceptional rotations are chosen simultaneously over all indices.
-/

@[expose] public section
noncomputable section

namespace HeunSpectralTrees.Periods
open Complex Set

/-- A complex number with zero real part has norm equal to the absolute
value of its imaginary part. -/
theorem norm_eq_abs_im {z : ℂ} (h : z.re = 0) : ‖z‖ = |z.im| := by
  rw [Complex.norm_def, Complex.normSq_apply, h, zero_mul, zero_add,
    Real.sqrt_mul_self_eq_abs]

/-- At a fixed nonzero value, the exceptional rotations belong to a set of
at most two explicitly given points on the circle. -/
theorem exceptional_rotation_pair {z b : ℂ} (hz : z ≠ 0) (hb : ‖b‖ = 1)
    (h : (z / b).re = 0) :
    b ∈ ({z / ((‖z‖ : ℂ) * I), z / ((-‖z‖ : ℂ) * I)} : Set ℂ) := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  have he := norm_eq_abs_im h
  rw [norm_div, hb, div_one] at he
  have hcancel : b = z / (z / b) := by field_simp
  rcases le_total 0 (z / b).im with hi | hi
  · rw [abs_of_nonneg hi] at he
    have hc : z / b = (‖z‖ : ℂ) * I := by rw [Complex.ext_iff]; simp [he, h]
    rw [hc] at hcancel
    exact Or.inl hcancel
  · rw [abs_of_nonpos hi] at he
    have hc : z / b = (-‖z‖ : ℂ) * I := by rw [Complex.ext_iff]; simp [he, h]
    rw [hc] at hcancel
    exact Or.inr hcancel

/-- A real analytic function on a connected chart with a witness of
nonvanishing has at most countably many zeros on that chart. -/
theorem analytic_zeros_countable {U : Set ℝ} {f : ℝ → ℝ} (hU : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) {u : ℝ} (hu : u ∈ U) (hne : f u ≠ 0) :
    ({x | f x = 0} ∩ U).Countable := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hU with he | hd
  · exact (hne (he hu)).elim
  · apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_of_codiscreteWithin
    exact hd

/-- The parameterized analytic content of Proposition 9.4. For almost every
rotation in the sense of countable exceptions, even the union over all
charts and cycles has only countably many points. The chart maps need not
be one-to-one. -/
theorem countable_rotated_locus {ι : Type*} [Countable ι]
    (U : ι → Set ℝ) (p f : ι → ℝ → ℂ)
    (hU : ∀ i, IsPreconnected (U i))
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (U i))
    (hn : ∀ i, ∃ x ∈ U i, f i x ≠ 0) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ b : ℂ, ‖b‖ = 1 → b ∉ E →
      {z : ℂ | ∃ i x, x ∈ U i ∧ z = b * p i x ∧ (f i x / b).re = 0}.Countable := by
  choose u hu hne using hn
  let pair (w : ℂ) := ({w / ((‖w‖ : ℂ) * I), w / ((-‖w‖ : ℂ) * I)} : Set ℂ)
  refine ⟨⋃ i, pair (f i (u i)), countable_iUnion fun i => ?_, ?_⟩
  · exact (countable_singleton _).insert _
  intro b hb hbE
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  let Z (i : ι) := {x | (f i x / b).re = 0} ∩ U i
  have hc (i : ι) : (Z i).Countable := by
    have ha : AnalyticOnNhd ℝ (fun x => (f i x / b).re) (U i) := by
      intro x hx
      have hd : AnalyticAt ℝ (fun t => f i t / b) x :=
        (hf i x hx).div (analyticAt_const (v := b)) hb0
      exact (Complex.reCLM.analyticAt _).comp hd
    refine analytic_zeros_countable (hU i) ha (hu i) ?_
    intro hz
    exact hbE (mem_iUnion.mpr ⟨i, exceptional_rotation_pair (hne i) hb hz⟩)
  refine (countable_iUnion (fun i => (hc i).image (fun x => b * p i x))).mono ?_
  rintro z ⟨i, x, hx, rfl, hz⟩
  exact mem_iUnion.mpr ⟨i, x, ⟨hz, hx⟩, rfl⟩

end HeunSpectralTrees.Periods


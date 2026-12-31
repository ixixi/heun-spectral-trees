module

public import HeunSpectralTrees.Selection.MovingDomain
public import HeunSpectralTrees.Selection.ZeroMeasures

/-!
# From weak convergence to zero counts with multiplicity
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology
open scoped ENNReal Classical

namespace HeunSpectralTrees.Selection

theorem pointMasses_count (m : Multiset ℂ) (Ω : Set ℂ) :
    pointMasses m Ω = (m.countP (· ∈ Ω) : ℝ≥0∞) := by
  induction m using Multiset.induction_on with
  | empty => simp [pointMasses]
  | cons x m ih =>
    by_cases h : x ∈ Ω <;>
      simp [pointMasses_cons, ih, Measure.dirac_apply, Set.indicator, h,
        add_comm]

/-- The zero polynomial and constants have no role in the positive-degree formula. -/
theorem zeroMeasure_jet_count {S : ℂ[X]} {l : ℕ} (hl : l < S.natDegree) (Ω : Set ℂ) :
    ((zeroMeasure (jet S l) : Measure ℂ) Ω).toReal =
      ((jet S l).roots.countP (· ∈ Ω) : ℝ) / ((S.natDegree - l : ℕ) : ℝ) := by
  rw [zeroMeasure_jet_eq hl, Measure.smul_apply, smul_eq_mul, pointMasses_count]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

variable {S : ℕ → ℂ[X]} {l : ℕ} {σ : ProbabilityMeasure ℂ} {Ω : Set ℂ} {D : ℕ → Set ℂ}

theorem tendsto_jet_counts_moving
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (hw : Tendsto (fun i ↦ zeroMeasure (jet (S i) l)) atTop (𝓝 σ))
    (hΩ : (σ : Measure ℂ) (frontier Ω) = 0)
    (h : ∀ K : Set ℂ, IsCompact K → Disjoint K (frontier Ω) →
      ∀ᶠ i in atTop, ∀ z ∈ K, z ∈ D i ↔ z ∈ Ω) :
    Tendsto (fun i ↦ ((jet (S i) l).roots.countP (· ∈ D i) : ℝ) /
      (((S i).natDegree - l : ℕ) : ℝ)) atTop (𝓝 (((σ : Measure ℂ) Ω).toReal)) := by
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (σ : Measure ℂ) Ω)).comp
    (tendsto_moving_domain hw hΩ h)
  refine ht.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop l)] with i hi
  exact zeroMeasure_jet_count hi (D i)

theorem tendsto_jet_counts
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (hw : Tendsto (fun i ↦ zeroMeasure (jet (S i) l)) atTop (𝓝 σ))
    (hΩ : (σ : Measure ℂ) (frontier Ω) = 0) :
    Tendsto (fun i ↦ ((jet (S i) l).roots.countP (· ∈ Ω) : ℝ) /
      (((S i).natDegree - l : ℕ) : ℝ)) atTop (𝓝 (((σ : Measure ℂ) Ω).toReal)) :=
  tendsto_jet_counts_moving (D := fun _ ↦ Ω) hd hw hΩ fun _ _ _ ↦
    Eventually.of_forall fun _ _ _ ↦ Iff.rfl

end HeunSpectralTrees.Selection

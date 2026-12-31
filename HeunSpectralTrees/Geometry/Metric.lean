module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The moving metric and the shortest-ray test

Finite curves are parametrized by integrating their velocities, so only
absolutely continuous competitors enter the path comparison. We require
integrability of the weighted speed separately. Values of the density
at the isolated singular points use the totalized field operations.
-/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open MeasureTheory Polynomial Set Filter

variable (k : ℕ) (Q : Polynomial ℂ) (t : ℂ)

/-- Conformal density of the moving metric away from its isolated tips. -/
def density (z : ℂ) : ℝ := ‖(z - t) / Q.eval z‖ ^ (1 / (k : ℝ))

theorem density_nonneg (z : ℂ) : 0 ≤ density k Q t z :=
  Real.rpow_nonneg (norm_nonneg _) _

/-- The set of costs uses an arbitrary time interval [0,L]. -/
def pathCosts (z : ℂ) (S : Set ℂ) : Set ℝ :=
  {r | ∃ (L : ℝ) (v : ℝ → ℂ), 0 ≤ L ∧ IntervalIntegrable v volume 0 L ∧
    (z + ∫ x in (0 : ℝ)..L, v x) ∈ S ∧
    let f := fun x => density k Q t (z + ∫ u in (0 : ℝ)..x, v u) * ‖v x‖
    IntervalIntegrable f volume 0 L ∧ r = ∫ x in (0 : ℝ)..L, f x}

def distanceTo (z : ℂ) (S : Set ℂ) : ℝ := sInf (pathCosts k Q t z S)

theorem cost_nonneg (z : ℂ) (S : Set ℂ) (r : ℝ) (h : r ∈ pathCosts k Q t z S) :
    0 ≤ r := by
  obtain ⟨L, v, hL, _, _, _, rfl⟩ := h
  exact intervalIntegral.integral_nonneg_of_forall hL fun x =>
    mul_nonneg (density_nonneg k Q t _) (norm_nonneg _)

theorem distanceTo_nonneg (z : ℂ) (S : Set ℂ) : 0 ≤ distanceTo k Q t z S :=
  Real.sInf_nonneg (cost_nonneg k Q t z S)

theorem distanceTo_le {z : ℂ} {S : Set ℂ} {r : ℝ}
    (h : r ∈ pathCosts k Q t z S) : distanceTo k Q t z S ≤ r :=
  csInf_le ⟨0, fun x hx => cost_nonneg k Q t z S x hx⟩ h

theorem distanceTo_self (z : ℂ) : distanceTo k Q t z {z} = 0 := by
  apply le_antisymm _ (distanceTo_nonneg k Q t z {z})
  apply distanceTo_le
  refine ⟨0, fun _ => 0, le_rfl, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Straight chords give competitors in the path metric. -/
theorem distanceTo_le_chord (z v : ℂ) (hv : ‖v‖ = 1) {L : ℝ} (hL : 0 ≤ L)
    (hi : IntervalIntegrable (fun x : ℝ => density k Q t (z + (x : ℂ) * v)) volume 0 L) :
    distanceTo k Q t z {z + (L : ℂ) * v} ≤
      ∫ x in (0 : ℝ)..L, density k Q t (z + (x : ℂ) * v) := by
  apply distanceTo_le
  refine ⟨L, fun _ => v, hL, intervalIntegrable_const, ?_, ?_, ?_⟩
  · simp [Complex.real_smul]
  · simpa only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, hv, mul_one]
      using hi
  · simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, hv, mul_one]

/-- Radial primitive on the normalized sheet at infinity. The real part is
taken after the complex k-th root, using the branch near one. -/
def endHeight (z : ℂ) : ℝ :=
  Real.log ‖z‖ - ∫ u in Ioi (1 : ℝ),
    let w := (u : ℂ) * z
    (((w ^ k * (w - t) / Q.eval w) ^ (1 / (k : ℂ))).re - 1) / u

/-- Only the exterior part of the radial formula is used for the levels. -/
def highLevel (L : ℝ) : Set ℂ :=
  {z | 1 + ‖t‖ + (Q.roots.map fun ξ => ‖ξ‖).sum ≤ ‖z‖ ∧ endHeight k Q t z = L}

def metricHeight : ℝ := limUnder atTop fun L : ℝ =>
  L - distanceTo k Q t t (highLevel k Q t L)

/-- Negative times are fixed at the moving tip to make equality of functions
the same as equality of the parametrized rays. -/
def IsShortestRay (γ : ℝ → ℂ) : Prop :=
  (∀ s ≤ 0, γ s = t) ∧ Continuous γ ∧
  (∀ r s : ℝ, 0 ≤ r → r ≤ s → distanceTo k Q t (γ r) {γ s} = s - r) ∧
  ∀ᶠ L : ℝ in atTop, γ (distanceTo k Q t t (highLevel k Q t L)) ∈ highLevel k Q t L

def IsTie : Prop :=
  ∃ γ δ : ℝ → ℂ, IsShortestRay k Q t γ ∧ IsShortestRay k Q t δ ∧ γ ≠ δ

def spectralTree : Set ℂ :=
  (Q.roots.toFinset : Set ℂ) ∪ {z | Q.eval z ≠ 0 ∧ IsTie k Q z}

/-- No shortest ray revisits a point, including a tip. -/
theorem IsShortestRay.injOn {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ}
    (hγ : IsShortestRay k Q t γ) : InjOn γ (Ici 0) := by
  have aux (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (h : γ r = γ s) : r = s := by
    have hd := hγ.2.2.1 r s hr hrs
    rw [h, distanceTo_self] at hd
    exact (sub_eq_zero.mp hd.symm).symm
  intro r hr s hs h
  rcases le_total r s with hrs | hsr
  · exact aux _ _ hr hrs h
  · exact (aux _ _ hs hsr h.symm).symm

end HeunSpectralTrees.Geometry

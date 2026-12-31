module

public import HeunSpectralTrees.Geometry.Chord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A strict saving for a broken line past a positive-curvature tip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open MeasureTheory Set

variable {d p : ℝ}

/-- For slope bound 1+4d², the cutoff of the inverse power at d
produces a strict net saving. -/
def bypassFactor (p d : ℝ) : ℝ := (1+4*d^2) * (1+p*d^(p+1))

theorem exists_bypass_factor (hp : -1 < p) (hp' : p < 0) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ 0 < bypassFactor p d ∧ bypassFactor p d < 1 := by
  let d := -p/8
  have hd : 0 < d := by unfold d; linarith
  have hd' : d < 1/2 := by unfold d; linarith
  have h₁ : d ^ (p+1) ≤ 1 := Real.rpow_le_one hd.le (by linarith) (by linarith)
  have h₂ : d ≤ d ^ (p+1) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd (by linarith)
      (show p+1 ≤ 1 by linarith)
  have hpos : 0 < 1+p*d^(p+1) := by
    linarith [mul_le_mul_of_nonpos_left h₁ hp'.le]
  refine ⟨d,hd,hd',mul_pos (by positivity) hpos,?_⟩
  unfold bypassFactor
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonpos_left h₂ hp'.le)) (by positivity : 0 ≤ 1+4*d^2)).trans_lt
  have hneg : 4*d+p+4*d^2*p < 0 := by
    have hh : 4*d+p < 0 := by unfold d; linarith
    exact add_neg_of_neg_of_nonpos hh (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp'.le)
  linarith [mul_neg_of_pos_of_neg hd hneg]

/-- The saving persists under a small multiplicative perturbation of
the density. Constants A and B will bound its continuous factor. -/
theorem bypass_constants (hp : -1 < p) (hp' : p < 0) {g : ℝ} (hg : 0 < g) :
    ∃ d A B : ℝ, 0 < d ∧ d < 1/2 ∧ 0 < A ∧ A < g ∧ g < B ∧
      B * bypassFactor p d < A := by
  obtain ⟨d,hd,hd',h₀,h₁⟩ := exists_bypass_factor hp hp'
  have hg' : g * bypassFactor p d < g := by simpa using mul_lt_mul_of_pos_left h₁ hg
  obtain ⟨A,hA,hA'⟩ := exists_between hg'
  obtain ⟨B,hB,hB'⟩ := exists_between ((lt_div_iff₀ h₀).mpr hA)
  exact ⟨d,A,B,hd,hd',(mul_pos hg h₀).trans hA,hA',hB,(lt_div_iff₀ h₀).mp hB'⟩

/-- Integrate a power bound on the long piece and a constant bound
near the tip. The cutoff interval contributes exactly d^(p+1). -/
theorem cutoff_integral (hp : -1 < p) (hd : 0 < d) (hd' : d < 1/2)
    {B : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x)
    (h₀ : ∀ u ∈ Ioo 0 d, f u ≤ B * d ^ p)
    (h₁ : ∀ u ∈ Ioo d 1, f u ≤ B * u ^ p) :
    IntervalIntegrable f volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, f x) ≤ B * (1+p*d^(p+1)) / (p+1) := by
  obtain ⟨hi,hleft⟩ := interval_comparison hd.le hf hf'
    (intervalIntegrable_const (c := B * d ^ p)) h₀
  obtain ⟨hj,hright⟩ := interval_comparison (by linarith : d ≤ 1) hf hf'
    ((intervalIntegral.intervalIntegrable_rpow' hp).const_mul B) h₁
  refine ⟨hi.trans hj,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  apply (add_le_add hleft hright).trans
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl hp),Real.one_rpow,
    Real.rpow_add hd,Real.rpow_one]
  have hn : p+1 ≠ 0 := by linarith
  exact le_of_eq (by field_simp; ring)

end HeunSpectralTrees.Geometry

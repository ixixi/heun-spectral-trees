module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orientation of the jump

The branch on the left is specified by an inequality on a half-normal.
The sign of the density is derived from this inequality and the equality
on the edge. The normal derivative is allowed to start out non-strict
until the separation of the action derivatives is used.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Complex Filter
open scoped Topology

private theorem right_slope_nonpos {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0)
    (he : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), f s ≤ f 0) : a ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [he, self_mem_nhdsWithin] with s hs hs'
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hs')) (sub_nonpos.mpr hs)

/-- An action difference along a regular edge. The curve has real
parameter and is required to have unit speed only at the base point. -/
theorem action_tangent {A : ℂ → ℂ} {γ : ℝ → ℂ} {D T : ℂ}
    (hd : HasDerivAt A D (γ 0)) (hγ : HasDerivAt γ T 0) (ht : ‖T‖ = 1)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), (A (γ s)).re = 0)
    (hl : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), (A (γ 0 + (s : ℂ) * (I * T))).re ≤ 0) :
    D * T = (‖D‖ : ℂ) * I ∧
    HasDerivAt (fun s => (A (γ s)).im) ‖D‖ 0 := by
  have h := hd.comp 0 hγ
  have hr : HasDerivAt (fun s => (A (γ s)).re) (D * T).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have hi : HasDerivAt (fun s => (A (γ s)).im) (D * T).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have hr0 : (D * T).re = 0 :=
    hr.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
  let n : ℝ → ℂ := fun s => γ 0 + (s : ℂ) * (I * T)
  have hn0 : n 0 = γ 0 := by simp [n]
  have hn : HasDerivAt n (I * T) 0 := by
    have h₀ : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
    simpa [n] using (h₀.mul_const (I * T)).const_add (γ 0)
  have hrn : HasDerivAt (fun s => (A (n s)).re) (D * (I * T)).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_of_eq 0 hn hn0.symm)
  have hle : (D * (I * T)).re ≤ 0 := by
    apply right_slope_nonpos hrn
    rw [hn0, he.self_of_nhds]
    exact hl
  have hnn : 0 ≤ (D * T).im := by
    rw [mul_comm I T, ← mul_assoc] at hle
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, neg_nonpos] at hle
    exact hle
  have him : ‖D‖ = (D * T).im := by
    calc
      ‖D‖ = ‖D * T‖ := by rw [norm_mul, ht, mul_one]
      _ = _ := by
        rw [Complex.norm_def, Complex.normSq_apply, hr0, zero_mul, zero_add,
          Real.sqrt_mul_self_eq_abs, abs_of_nonneg hnn]
  refine ⟨?_, him.symm ▸ hi⟩
  rw [Complex.ext_iff]; simp [hr0, him]

/-- Local identities in (4.2) with the orientation determined by the
winning action on each side. The last equality is a real density. -/
theorem jump_orientation {A B : ℂ → ℂ} {γ : ℝ → ℂ} {Ci Cj T : ℂ}
    (ha : HasDerivAt A (-Ci) (γ 0)) (hb : HasDerivAt B (-Cj) (γ 0))
    (hγ : HasDerivAt γ T 0) (ht : ‖T‖ = 1) (hne : Ci ≠ Cj)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), -(A (γ s)).re = -(B (γ s)).re)
    (hl : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ),
      -(B (γ 0 + (s : ℂ) * (I * T))).re < -(A (γ 0 + (s : ℂ) * (I * T))).re) :
    (A (γ 0) - B (γ 0)).re = 0 ∧
    HasDerivAt (fun z => A z - B z) (Cj - Ci) (γ 0) ∧
    0 < ‖Ci - Cj‖ / (2 * Real.pi) ∧
    (Cj - Ci) / (2 * Real.pi * I) * T = (↑(‖Ci - Cj‖ / (2 * Real.pi)) : ℂ) ∧
    HasDerivAt (fun s => (A (γ s) - B (γ s)).im / (2 * Real.pi))
      (‖Ci - Cj‖ / (2 * Real.pi)) 0 := by
  have hd : HasDerivAt (fun z => A z - B z) (Cj - Ci) (γ 0) := by
    convert ha.fun_sub hb using 1
    ring
  have he' : ∀ᶠ s in 𝓝 (0 : ℝ), (A (γ s) - B (γ s)).re = 0 :=
    he.mono fun s h => by rw [Complex.sub_re, sub_eq_zero]; exact neg_injective h
  have hl' : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ),
      (A (γ 0 + (s : ℂ) * (I * T)) - B (γ 0 + (s : ℂ) * (I * T))).re ≤ 0 :=
    hl.mono fun s h => by rw [Complex.sub_re, sub_nonpos]; exact (neg_lt_neg_iff.mp h).le
  obtain ⟨htan, him⟩ := action_tangent hd hγ ht he' hl'
  rw [norm_sub_rev Cj Ci] at htan him
  refine ⟨he'.self_of_nhds, hd,
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (mul_pos two_pos Real.pi_pos), ?_,
    him.div_const _⟩
  rw [div_mul_eq_mul_div, htan, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.I_ne_zero]

end HeunSpectralTrees.Periods


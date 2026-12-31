module

public import HeunSpectralTrees.Selection.GluePrimitive
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Logarithms and roots on a sector
-/

@[expose] public section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {U : Set ℂ} {a : ℂ} {f : ℂ → ℂ}

theorem NoHoles.exists_log (hn : NoHoles U) (hu : IsOpen U) (hc : IsPreconnected U)
    (ha : a ∈ U) (hf : AnalyticOnNhd ℂ f U) (hz : ∀ z ∈ U, f z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L U ∧ ∀ z ∈ U, Complex.exp (L z) = f z := by
  have h : AnalyticOnNhd ℂ (fun z ↦ deriv f z / f z) U :=
    fun z h ↦ (hf z h).deriv.div (hf z h) (hz z h)
  obtain ⟨L,h₀,hL⟩ := (primitive_no_holes hu hn h).with_val_at a (Complex.log (f a))
  have hd (z) (h : z ∈ U) : HasDerivAt (fun u ↦ Complex.exp (L u) / f u) 0 z := by
    have hh := (hL z h).cexp.div (hf z h).differentiableAt.hasDerivAt (hz z h)
    convert! hh using 1
    have he := hz z h
    field_simp
    ring
  have haL : AnalyticOnNhd ℂ L U := DifferentiableOn.analyticOnNhd
    (fun z h ↦ (hL z h).differentiableAt.differentiableWithinAt) hu
  refine ⟨L,haL,?_⟩
  intro z h
  have he := hu.is_const_of_deriv_eq_zero hc
    (show DifferentiableOn ℂ (fun u ↦ Complex.exp (L u) / f u) U from
      fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv) h ha
  rw [h₀,Complex.exp_log (hz _ ha),div_self (hz _ ha)] at he
  exact (div_eq_one_iff_eq (hz z h)).mp he

theorem NoHoles.exists_root (hn : NoHoles U) (hu : IsOpen U) (hc : IsPreconnected U)
    (ha : a ∈ U) (hf : AnalyticOnNhd ℂ f U) (hz : ∀ z ∈ U, f z ≠ 0) (hk : 0 < k) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B U ∧ ∀ z ∈ U, B z ^ k = f z := by
  obtain ⟨L,hL,he⟩ := hn.exists_log hu hc ha hf hz
  have hn' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun z ↦ Complex.exp (L z / k),fun z h ↦
    ((hL z h).div analyticAt_const hn').cexp,?_⟩
  intro z h
  rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ hn',he z h]

end HeunSpectralTrees.Selection

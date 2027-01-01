module

public import HeunSpectralTrees.LowContact.BankLift

@[expose] public section

/-! # The phase of a normalized ordered moment -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)} {t : ℝ}

def rayBase (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  tips Q i * Complex.exp (Q i / k)

def normalizedW (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  radialMoment Q i 0 / rayBase Q i

theorem rayBase_ne (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : rayBase Q i ≠ 0 :=
  mul_ne_zero (tips_ne Q i) (Complex.exp_ne_zero _)

theorem root_phase (k : ℕ) (ht : 0 < t) : Phase ((t:ℂ)^((k:ℂ)⁻¹)) 0 := by
  have he := phase_real_mul (a := 0) (Real.rpow_pos_of_pos ht ((k:ℝ)⁻¹))
  rwa [turn_zero,mul_one,Complex.ofReal_cpow ht.le,Complex.ofReal_inv,Complex.ofReal_natCast] at he

theorem normalized_phase (ht : t ∈ core) (hm : t ∉ marks Q i) :
    Phase (rawCut Q i 0 t / rayBase Q i) (totalAngle Q i t / (k:ℝ)) := by
  have he := phase_mul (root_phase k ht.1) (product_angle hm)
  rw [zero_add] at he
  rw [rawCut,prefactor,pow_zero,mul_one,show tips Q i * Complex.exp (Q i / k) = rayBase Q i from rfl,
    mul_assoc,mul_div_cancel_left₀ _ (rayBase_ne Q i)]
  exact he

theorem phase_interval (hk : 1 < k) (hQ : Good Q) {l u : ℝ} (hw : u-l < k)
    (hr : ∀ t ∈ core, l ≤ totalAngle Q i t ∧ totalAngle Q i t ≤ u) :
    ∃ a, Phase (normalizedW Q i) (a/k) ∧ l ≤ a ∧ a ≤ u := by
  have hf : Integrable (fun t => rawCut Q i 0 t / rayBase Q i) pieceMeasure :=
    (raw_integrable hk hQ i 0).div_const _
  have ha : ∀ᵐ t ∂pieceMeasure, t ∉ marks Q i := ae_restrict_of_ae
    (ae_iff.mpr (by simpa using (marks_finite Q i).measure_zero (μ := volume)))
  have hp : ∀ᵐ t ∂pieceMeasure, Phase (rawCut Q i 0 t / rayBase Q i)
      (totalAngle Q i t / (k:ℝ)) ∧ totalAngle Q i t ∈ Icc l u := by
    filter_upwards [on_piece,ha] with t ht hm using ⟨normalized_phase ht hm,hr t ht⟩
  obtain ⟨a,he,ha'⟩ := integral_bounds (s := fun x => x ∈ Icc l u)
    (φ := totalAngle Q i) (show (0:ℝ) < k by exact_mod_cast (show 0 < k by omega))
    hf hp (fun _ h => h) hw
  rw [integral_div,pieceMeasure] at he
  rw [show Ioo (0:ℝ) 1=core from rfl,raw_integral hQ] at he
  exact ⟨a,he,ha'.lower (fun _ h => h.1),ha'.upper (fun _ h => h.2)⟩

end Broken
end HeunSpectralTrees.LowContact.Motion

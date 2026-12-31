module

public import HeunSpectralTrees.Selection.GluePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional parameters on the positively oriented arc between two rays
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {v b : ℂ} {θ L : ℝ}

def arcParam (b v : ℂ) : ℝ := π - cutAngle b v

theorem arcParam_spec (hb : ‖b‖ = 1) (hv : ‖v‖ = 1) (hne : v ≠ b) :
    arcParam b v ∈ Ioo 0 (2*π) ∧ phase (arcParam b v) * b = v := by
  obtain ⟨_,hh,he⟩ := cutAngle_spec hb hv hne
  constructor
  · unfold arcParam
    constructor <;> linarith [hh.1,hh.2]
  · have hn : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero)
    rw [arcParam,phase_sub,phase_pi,he,div_div_eq_mul_div,div_mul_cancel₀ _ hn,
      neg_one_mul,neg_neg]

theorem arcParam_phase (hb : ‖b‖ = 1) (hθ : θ ∈ Ioo 0 (2*π)) :
    phase θ * b ≠ b ∧ arcParam b (phase θ * b) = θ := by
  have hn : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  have hne : phase θ * b ≠ b := by
    intro he
    apply phase_gap_ne (show θ - 0 ∈ Ioo 0 (2*π) by simpa using hθ)
    exact mul_right_cancel₀ hn (by simpa [phase] using he)
  obtain ⟨h,h'⟩ := arcParam_spec hb (show ‖phase θ * b‖ = 1 by rw [norm_mul,hb,phase_one,one_mul]) hne
  exact ⟨hne,phase_inj_of_Ioo h hθ (mul_right_cancel₀ hn h')⟩

theorem arcParam_gap (hb : ‖b‖ = 1) (hL : L ∈ Ioo 0 (2*π)) (hθ : θ ∈ Ioo 0 (2*π))
    (hne : θ ≠ L) :
    cutAngle (phase L * b) (phase θ * b) < cutAngle b (phase θ * b) ↔ θ < L := by
  have hb' : ‖phase L * b‖ = 1 := by rw [norm_mul,phase_one,hb,one_mul]
  have hh := (arcParam_phase hb hθ).2
  rcases hne.lt_or_gt with h|h
  · have h₁ := (arcParam_phase hb' (show θ-L+2*π ∈ Ioo 0 (2*π) from
      ⟨by linarith [hθ.1,hL.2],by linarith⟩)).2
    rw [← mul_assoc,← phase_add,show θ-L+2*π+L=θ+2*π by ring,phase_add,
      show phase (2*π) = 1 by rw [two_mul,phase_add,phase_pi,neg_one_mul,neg_neg],
      mul_one] at h₁
    unfold arcParam at h₁ hh
    exact iff_of_true (by linarith [hL.2]) h
  · have h₁ := (arcParam_phase hb' (show θ-L ∈ Ioo 0 (2*π) from
      ⟨by linarith,by linarith [hθ.2,hL.1]⟩)).2
    rw [← mul_assoc,← phase_add,sub_add_cancel] at h₁
    unfold arcParam at h₁ hh
    exact iff_of_false (by linarith [hL.1]) h.not_gt

end HeunSpectralTrees.Selection

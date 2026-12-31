module

public import HeunSpectralTrees.Geometry.TipWinner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The squared radius on an analytic line of equal heights -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open scoped ComplexConjugate
variable {F : ℂ → ℂ} {b : ℂ}

theorem inverse_radial_sign {a b : ℂ} (h : (b*a).im < 0) :
    inner ℝ b (a⁻¹ * Complex.I) < 0 := by
  have hn : a ≠ 0 := by intro he; simp [he] at h
  have hp : 0 < Complex.normSq a := Complex.normSq_pos.mpr hn
  rw [Complex.inner,show a⁻¹ * Complex.I * conj b = Complex.I * conj b / a by ring,
    Complex.div_re,Complex.I_mul_re,Complex.I_mul_im,Complex.conj_re,Complex.conj_im,
    neg_neg,← add_div]
  rw [Complex.mul_im,add_comm] at h
  exact div_neg_of_neg_of_pos h hp

theorem inverse_imaginary (h : AnalyticAt ℂ F b) (ht : (b*deriv F b).im < 0) :
    ∃ w : ℝ → ℂ, w 0 = b ∧ AnalyticAt ℝ w 0 ∧
      HasDerivAt w ((deriv F b)⁻¹*Complex.I) 0 ∧
      ∀ᶠ x : ℝ in 𝓝 0, F (w x) = F b + (x:ℂ)*Complex.I := by
  have hn : deriv F b ≠ 0 := by intro he; simp [he] at ht
  let G := h.hasStrictDerivAt.localInverse F _ b hn
  have ha : AnalyticAt ℂ G (F b) := h.analyticAt_localInverse hn
  have hd : HasDerivAt G (deriv F b)⁻¹ (F b) := (h.hasStrictDerivAt.to_localInverse hn).hasDerivAt
  have h₁ : G (F b) = b := (h.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have h₂ : ∀ᶠ z in 𝓝 (F b), F (G z) = z := h.hasStrictDerivAt.eventually_right_inverse hn
  let A := fun z : ℂ => F b + z*Complex.I
  have he : A (↑(0:ℝ)) = F b := by simp [A]
  have hd' : HasDerivAt A Complex.I (↑(0:ℝ)) := by
    simpa only [one_mul] using (((hasDerivAt_id' (↑(0:ℝ))).mul_const Complex.I).const_add (F b))
  have ha' : AnalyticAt ℂ A (↑(0:ℝ)) := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  rw [← he] at ha hd h₂
  refine ⟨fun t => G (A t),(congrArg G he).trans h₁,?_,(hd.comp _ hd').comp_ofReal,?_⟩
  · exact ((ha.comp ha').restrictScalars (𝕜 := ℝ)).comp
      (f := fun t : ℝ => (t:ℂ)) (Complex.ofRealCLM.analyticAt _)
  · exact hd'.comp_ofReal.continuousAt.eventually h₂

end HeunSpectralTrees.Geometry

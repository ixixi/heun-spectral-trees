module

public import HeunSpectralTrees.WidthClosure.Growth
import Mathlib.Tactic.Linarith

/-! # A uniform bound on the roots of normalized full ties -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric

variable {k : ℕ} {X : Fin (k+1) → ℂ}

theorem height_zero (hk : 2 ≤ k) (h : X ∈ normalizedTies k) :
    metricHeight k (rootPolynomial X) 0 = 0 := by
  obtain ⟨γ,hγ,he⟩ := h.2.2
  have hh := hγ.terminal_norm (by omega) (natDegree_rootPolynomial X)
    (monic_rootPolynomial X) (regular hk h)
  rw [he,norm_one] at hh
  exact Real.exp_injective (hh.symm.trans Real.exp_zero.symm)

theorem normalized_bound (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ X ∈ normalizedTies k, ‖X‖ ≤ C := by
  obtain ⟨c,hc⟩ := normalized_height_lower (k := k) (by omega)
  refine ⟨Real.exp (-c),?_⟩
  intro X h
  have hn : X ≠ 0 := fun e => (divisor_ne_zero.mp h.1).1 0 (by rw [e];rfl)
  let b := ((‖X‖:ℂ)⁻¹)
  have hp := norm_pos_iff.mpr hn
  have hb : b ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
  have he : ‖b‖ = ‖X‖⁻¹ := by simp [b]
  have hs : similar 0 b (X,(0:ℂ)) = (b • X,0) := by
    apply Prod.ext
    · funext j
      simp [similar]
    · simp [similar]
  have hm := similar_multiplicity (p := (X,0)) (regular hk h) hb 0
  have hh := similar_height (p := (X,0)) (by omega) (regular hk h) hb 0
  rw [hs] at hm hh
  change metricHeight k (rootPolynomial (b • X)) 0 =
    metricHeight k (rootPolynomial X) 0 + Real.log ‖b‖ at hh
  obtain ⟨h₁,h₂⟩ := sphere_root (show ‖b • X‖ = 1 by
    rw [norm_smul,he,inv_mul_cancel₀ hp.ne'])
  have h₃ := hc _ hm h₁ h₂
  rw [hh,height_zero hk h,he,Real.log_inv] at h₃
  exact (Real.log_le_iff_le_exp hp).mp (by linarith)

end HeunSpectralTrees.WidthClosure

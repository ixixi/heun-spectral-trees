module

public import HeunSpectralTrees.LowRadial.WidthPlan

@[expose] public section

/-! # Choosing a common terminal multiplier without changing the ordered fan -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology Geometry Selection HeunSpectralTrees.Finite Real LowContact.Motion
open WidthClosure
noncomputable section

variable {k : ℕ} {X A : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ} {c : ℂ}

theorem rescale_fan (h : Fan X Γ) (hd : divisorProduct X ≠ 0) (hc : c ≠ 0) :
    Fan (c • X) (c • Γ) := by
  have hd' : divisorProduct (c • X) ≠ 0 := by
    rw [divisor_homogeneous]
    exact mul_ne_zero (pow_ne_zero _ hc) hd
  obtain ⟨a,ha⟩ := h.starts
  refine ⟨h.order,regular_multiplicity h.order (divisor_ne_zero.mp hd').2,divisor_nonroot hd',
    fun i => (scale_shortest h.order hd (h.ray i) hc).1,⟨c.arg+a,?_⟩⟩
  intro i
  rw [add_assoc,phase_add,phase_arg hc]
  simpa only [Pi.smul_apply,smul_eq_mul,sub_zero,unitDirection_mul] using
    (ha i).const_mul (unitDirection c)

theorem fan_full (h : Fan X Γ) (hs : SortedEnds A) (hc : c ≠ 0)
    (he : ∀ i, terminalCoefficient (Γ i) = c * A i) :
    divisorProduct X ≠ 0 ∧ Nat.card {γ // RayAt (X,(0:ℂ)) γ} = k+1 := by
  refine full_seams h.order h.mult h.ray ?_
  intro i j hij
  apply hs.injective
  apply mul_left_cancel₀ hc
  rw [← he,← he,hij]

theorem normalize_fan (h : Fan X Γ) (hs : SortedEnds A) (hc : c ≠ 0)
    (he : ∀ i, terminalCoefficient (Γ i) = c * A i) :
    Fan (c⁻¹ • X) (c⁻¹ • Γ) ∧
    c⁻¹ • X ∈ normalizedTies k ∧ ∀ i, terminalCoefficient ((c⁻¹ • Γ) i) = A i := by
  have hd := fan_full h hs hc he
  have hz : c ∈ rayEnds X := ⟨Γ 0,h.ray 0,by rw [he,hs.one,mul_one]⟩
  refine ⟨rescale_fan h hd.1 (inv_ne_zero hc),normalize_tie h.order hd.1 hd.2 hz,?_⟩
  intro i
  rw [Pi.smul_apply,(scale_shortest h.order hd.1 (h.ray i) (inv_ne_zero hc)).2,
    he,inv_mul_cancel_left₀ hc]

end
end HeunSpectralTrees.LowRadial

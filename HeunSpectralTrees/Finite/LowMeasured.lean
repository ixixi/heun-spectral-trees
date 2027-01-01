module

public import HeunSpectralTrees.Finite.LowPhysicalPath
public import HeunSpectralTrees.Finite.PhysicalMoments

@[expose] public section

/-! # Transported reciprocal periods give the physical axis integrals -/

namespace HeunSpectralTrees.Finite.Low

open Set MeasureTheory LowRadial LowContact.Motion LowContact.Motion.Broken
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} {X : ℝ → Fin (k+1) → ℂ}
    {g : ℝ → Fin (k+1) → ℝ → ℂ} {A : ℝ → Fin (k+1) → Arm}
    {t : ℝ} {Q : ℝ → Fin (k+1) → ℂ} {C : ℂ}

def axisValue (ℓ : Fin (k+1) → ℝ) (g : ℝ → Fin (k+1) → ℝ → ℂ) (t : ℝ) (j : Fin (k+1)) :=
  (↑((1-t)+t*ℓ j):ℂ) * ∫ s in core, 1/g t j s

theorem axes_integrable (h : MovingAxes ℓ X g) (ht : t ∈ unit) (j : Fin (k+1)) :
    IntegrableOn (fun s => 1/g t j s) core := by
  obtain ⟨_,_,d,hf,_,_,_,he⟩ := h.physical t ht
  rw [he]
  have hi : IntegrableOn (fun s => 1/d.axis j s) core := ((d j).paths (hf.adjacent j)).1.2
  refine IntegrableOn.congr_fun (hi.const_mul (d.tips 0)) ?_ measurableSet_Ioo
  intro s _
  simp [div_eq_mul_inv,mul_comm]

theorem axes_eta (h : MovingAxes ℓ X g)
    (he : ∀ t ∈ unit, ∀ j, (A t j).curve = g t j) (hl : LiftAxes ℓ X g A)
    (ht : t ∈ unit) (j : Fin (k+1)) : HasEta (A t j) ∧
    Broken.eta (A t j) * phaseWeight j =
      commonRotation k (lengthScale ℓ t) * axisValue ℓ g t j := by
  have hf : EqOn (fun s => (A t j).weight s/(A t j).curve s)
      (fun s => MovingAxes.speedWeight ℓ t j * (1/g t j s)) core := by
    intro s hs
    dsimp only
    rw [axes_weight h hl ht _ _ hs,he t ht]
    simp [div_eq_mul_inv]
  refine ⟨IntegrableOn.congr_fun ((axes_integrable h ht j).const_mul _) hf.symm measurableSet_Ioo,?_⟩
  rw [Broken.eta,setIntegral_congr_fun measurableSet_Ioo hf,integral_const_mul,
    mul_right_comm _ _ (phaseWeight j),speed_phase,mul_assoc,axisValue]

theorem from_moments (h : MovingAxes ℓ X g)
    (he : ∀ t ∈ unit, ∀ j, (A t j).curve = g t j) (hl : LiftAxes ℓ X g A)
    (ht : t ∈ unit) (hn : C ≠ 0) {q : Fin (k+1) → ℂ} (hq : Good q)
    (σ : Equiv.Perm (Fin (k+1))) (hx : ∀ j, X t (σ j) = tips q j)
    {op : Operation k} (hm : Matches op (A t) q C)
    (hs : Clockwise (Acts k op (periods q))) : Clockwise (axisValue ℓ g t) := by
  have hf := axes_eta h he hl ht
  have hv := matches_eta h.order hl ht (fun j => (hf j).1) hq σ hx hm
  intro j
  rw [← factor_orientation (h.factor_ne t ht),← (hf j).2,← (hf (j+1)).2,hv,hv,
    factor_orientation (mul_ne_zero hn (scalar_ne q))]
  exact hs j

theorem measured_sign (h : MovingAxes ℓ X g)
    (he : ∀ t ∈ unit, ∀ j, (A t j).curve = g t j) (hl : LiftAxes ℓ X g A)
    (hp : PathData X Q A C) (hs : SingleContact k) (hr : Returns k)
    (ht : t ∈ unit) : Clockwise (axisValue ℓ g t) := by
  rcases (hp.track hs hr t ht).1 with ⟨hq,hm⟩ | ⟨hk,i,b,hq,hm⟩
  · exact from_moments h he hl ht hp.scale hq (Equiv.refl _) (fun i => (hp.logs _ ht i).symm)
      hm (radial_sign hp.order hq)
  exact from_moments h he hl ht hp.scale hq (Equiv.swap i (i+1))
    (fun l => ((swapLog_exp _ _ _).trans (hp.logs _ ht _)).symm) hm (exchange_sign hk hq b i)

end
end HeunSpectralTrees.Finite.Low

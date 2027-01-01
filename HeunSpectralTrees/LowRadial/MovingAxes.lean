module

public import HeunSpectralTrees.LowRadial.JointLift
public import HeunSpectralTrees.LowRadial.LengthScale
public import HeunSpectralTrees.LowRadial.LiftedContacts

@[expose] public section

/-! # The lifted star for normalized axes with interpolated lengths -/

namespace HeunSpectralTrees.LowRadial
open Set HeunSpectralTrees.Finite LowContact.Motion
noncomputable section

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} {x : ℝ → Fin (k+1) → ℂ}
    {g : ℝ → Fin (k+1) → ℝ → ℂ}

structure MovingAxes (ℓ : Fin (k+1) → ℝ) (x : ℝ → Fin (k+1) → ℂ)
    (g : ℝ → Fin (k+1) → ℝ → ℂ) : Prop where
  length : ∀ i, 0 < ℓ i
  cont : ∀ j, ContinuousOn (fun p : ℝ × ℝ => g p.1 j p.2) (unit ×ˢ unit)
  physical : ∀ t ∈ unit, ∃ (X : Fin (k+1) → ℂ) (Γ : Fin (k+1) → ℝ → ℂ) (d : Cycle Γ),
    Fan X Γ ∧ PhysicalEquation X d ∧ (∃ r : ℝ, ∀ i, lengths Γ i = r * ((1-t)+t*ℓ i)) ∧
    x t = (fun j => d.tips j / d.tips 0) ∧ g t = (fun j s => d.axis j s / d.tips 0)

namespace MovingAxes

def speedWeight (ℓ : Fin (k+1) → ℝ) (t : ℝ) (j : Fin (k+1)) :=
  flatWeight k j (lengthScale ℓ t) ((1-t)+t*ℓ j)

variable (h : MovingAxes ℓ x g)
include h

theorem order : 2 ≤ k := by
  obtain ⟨_,_,_,hf,_⟩ := h.physical 0 (by simp [unit])
  exact hf.order

theorem finish (t) (ht : t ∈ unit) (j) : g t j 1 = x t j := by
  obtain ⟨_,_,d,_,_,_,hx,hg⟩ := h.physical t ht
  rw [hx,hg]
  rfl

theorem tips : ContinuousOn x unit := by
  apply continuousOn_pi.mpr
  intro j
  exact ((h.cont j).comp (f := fun t => (t,1)) (by fun_prop)
    (fun _ ht => ⟨ht,show (1:ℝ) ∈ unit by simp [unit]⟩)).congr
    fun t ht => (h.finish _ ht j).symm

theorem injective (t) (ht : t ∈ unit) : Function.Injective (x t) := by
  obtain ⟨_,_,d,hf,_,_,hx,_⟩ := h.physical t ht
  rw [hx]
  exact fun _ _ e => d.distinct hf (mul_right_cancel₀ (inv_ne_zero (d.nonzero hf 0)) (by simpa only [div_eq_mul_inv] using e))

theorem nonzero (t) (ht : t ∈ unit) (j) : x t j ≠ 0 := by
  obtain ⟨_,_,d,hf,_,_,hx,_⟩ := h.physical t ht
  rw [hx]
  exact div_ne_zero (d.nonzero hf j) (d.nonzero hf 0)

theorem first (t) (ht : t ∈ unit) : x t 0 = 1 := by
  obtain ⟨_,_,d,hf,_,_,hx,_⟩ := h.physical t ht
  rw [hx]
  exact div_self (d.nonzero hf 0)

theorem axes (t) (ht : t ∈ unit) (j) : RegularAxis (x t) (g t j) (speedWeight ℓ t j) := by
  obtain ⟨X,Γ,d,hf,hd,⟨r,hr⟩,hx,hg⟩ := h.physical t ht
  rw [hx,hg,speedWeight,lengthScale_eq hf h.length ht hr]
  exact rotated_axis hf hd _ (hr j)

theorem factor_ne (t) (ht : t ∈ unit) : commonRotation k (lengthScale ℓ t) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (lengthScale_pos h.order h.length ht).ne')
    (Complex.exp_ne_zero _)

theorem weight_ne (t) (ht : t ∈ unit) (j) : speedWeight ℓ t j ≠ 0 :=
  mul_ne_zero (mul_ne_zero (h.factor_ne _ ht) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (interpolation_pos h.length ht j).ne')

theorem weight_cont (j) : ContinuousOn (fun t => speedWeight ℓ t j) unit := by
  unfold speedWeight flatWeight commonRotation
  have hc := lengthScale_continuous h.order h.length
  fun_prop

theorem lift : ∃ arms : ℝ → Fin (k+1) → Arm,
    (∀ t ∈ unit, ∀ j, (arms t j).curve = g t j) ∧
    LiftedStar x arms (fun t j => deriv (g t j))
      (fun t j s => speedWeight ℓ t j / deriv (g t j) s) :=
  moving_lift (by have := h.order;omega) h.tips h.cont h.weight_cont h.weight_ne h.axes h.finish

end MovingAxes
end
end HeunSpectralTrees.LowRadial

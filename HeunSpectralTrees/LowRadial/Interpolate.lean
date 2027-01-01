module

public import HeunSpectralTrees.LowRadial.ScaleMotion

@[expose] public section

/-! # Interpolation from equal lengths to any specified full physical fan -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite
open WidthClosure LowContact.Motion
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    {d : Cycle Γ}

theorem interpolate_fan (h : Fan X Γ) (hd : PhysicalEquation X d) :
    ∃ (Y : ℝ → Fin (k+1) → ℂ) (Δ : ℝ → Fin (k+1) → ℝ → ℂ) (e : ∀ t, Cycle (Δ t)),
      MovingAxes (lengths Γ) (fun t j => (e t).tips j / (e t).tips 0)
        (fun t j s => (e t).axis j s / (e t).tips 0) ∧
      Fan (Y 0) (Δ 0) ∧ PhysicalEquation (Y 0) (e 0) ∧
      (∀ i j, lengths (Δ 0) i = lengths (Δ 0) j) ∧ (e 1).axis = d.axis := by
  choose Y Δ e hf he hterm hlast using choose_path h hd
  refine ⟨Y,Δ,e,motion_at_scale h.order h.lengths_pos (end_ne h) hf he hterm,
    hf 0,he 0,?_,hlast 1 rfl⟩
  have ht : (0:ℝ) ∈ unit := by simp [unit]
  have hl := realized_lengths (hf 0) h.lengths_pos ht (hterm 0 ht)
  intro i j
  rw [hl,hl,zero_mul,zero_mul]

theorem interpolate_axes {Δ : Fin (k+1) → ℝ → ℂ} {e : Cycle Δ}
    (he : e.axis = d.axis) :
    (fun j s => e.axis j s / e.tips 0) = (fun j s => d.axis j s / d.tips 0) := by
  simp only [Cycle.tips,he]

end
end HeunSpectralTrees.LowRadial

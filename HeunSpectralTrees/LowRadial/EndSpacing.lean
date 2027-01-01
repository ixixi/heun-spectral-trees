module

public import HeunSpectralTrees.LowRadial.FanScale

@[expose] public section

/-! # The starting datum at the prescribed end and the lengths at intermediate times -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology Geometry Selection HeunSpectralTrees.Finite Real LowContact.Motion
open WidthClosure LowContact.Hull
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    {ℓ : Fin (k+1) → ℝ} {t : ℝ} {c : ℂ}

theorem end_ne (h : Fan X Γ) : terminalCoefficient (Γ 0) ≠ 0 :=
  ((h.ray 0).terminal_limit h.pos (natDegree_rootPolynomial X)
    (monic_rootPolynomial X) h.mult).1

theorem final_width (h : Fan X Γ) (i : Fin (k+1)) :
    pathWidth (lengths Γ) 1 i = widths Γ i := by
  have hg : lengthScale (lengths Γ) 1 = 1 :=
    lengthScale_eq h h.lengths_pos (by simp [unit]) (fun i => by simp)
  rw [pathWidth,hg]
  simp only [one_mul,sub_self,zero_add,lengths,axisLength]
  have hp := tip_sine h.order
  field_simp

theorem final_ends (h : Fan X Γ) (i : Fin (k+1)) :
    terminalCoefficient (Γ i) = terminalCoefficient (Γ 0) * pathEnd (lengths Γ) 1 i := by
  induction i using Fin.induction with
  | zero =>
    rw [(pathEnd_sorted h.order h.lengths_pos (show (1:ℝ) ∈ unit by simp [unit])).one,mul_one]
  | succ i ih =>
    have he : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' (by simp [i.isLt])]
      rfl
    have hg : phase (widths Γ i.castSucc) * terminalCoefficient (Γ i.castSucc) =
        terminalCoefficient (Γ i.succ) := he ▸ (h.adjacent i.castSucc).width.2.2
    have hv : phase (widths Γ i.castSucc) * pathEnd (lengths Γ) 1 i.castSucc =
        pathEnd (lengths Γ) 1 i.succ := by
      rw [← final_width h,pathEnd,assigned_next
        (pathWidth_total h.order h.lengths_pos (by simp [unit])),he]
    rw [← hg,ih,mul_left_comm,hv]

theorem realized_lengths (h : Fan X Γ) (hℓ : ∀ i, 0 < ℓ i) (ht : t ∈ unit)
    (he : ∀ i, terminalCoefficient (Γ i) = c * pathEnd ℓ t i) (i : Fin (k+1)) :
    lengths Γ i = lengthScale ℓ t * ((1-t)+t*ℓ i) := by
  have hp (j) : terminalCoefficient (Γ j) ≠ 0 :=
    ((h.ray j).terminal_limit h.pos (natDegree_rootPolynomial X) (monic_rootPolynomial X) h.mult).1
  have h₁ := h.adjacent i
  have hw : widths Γ i = pathWidth ℓ t i := by
    apply phase_inj_of_Ioo h₁.width.1
      ⟨pathWidth_pos h.order hℓ ht i,pathWidth_small h.order hℓ ht i⟩
    apply mul_right_cancel₀ (hp i)
    have h₂ : phase (seamWidth (pairAt Γ i)) * terminalCoefficient (Γ i) = terminalCoefficient (Γ (i+1)) :=
      h₁.width.2.2
    rw [h₂,he,he,mul_left_comm,pathEnd,assigned_next (pathWidth_total h.order hℓ ht)]
  rw [lengths,axisLength,hw,pathWidth]
  have hs := tip_sine h.order
  field_simp

end
end HeunSpectralTrees.LowRadial

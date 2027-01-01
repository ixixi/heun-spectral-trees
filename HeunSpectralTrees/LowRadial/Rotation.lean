module

public import HeunSpectralTrees.LowRadial.FanMotion

@[expose] public section

/-! # Rotation of axes from rotation of the horizontal seams -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry HeunSpectralTrees.Finite LowContact.Motion
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem rotate_axes (h : Fan X Γ) (d : Cycle Γ) (hl : ∀ i j, lengths Γ i = lengths Γ j)
    (hrot : ∀ j s, Γ (j+1) s = phase (step k) * Γ j s)
    (j : Fin (k+1)) (s : ℝ) (hs : s ∈ unit) :
    d.axis j s = phase (j.val * step k) * d.axis 0 s := by
  have hdir := chartDir_positive h.order
  have hd (i) : DifferentiableOn ℂ (rescaledChart d i) (chartRegion (chartDir k)) :=
    fun z hz => (rescaled_deriv h _ hz).differentiableAt.differentiableWithinAt
  have he (i) : d.axis (i+1) s = phase (step k) * d.axis i s := by
    have ha : EqOn (rescaledChart d (i+1)) (fun z => phase (step k) * rescaledChart d i z)
        (closure (chartRegion (chartDir k))) := by
      refine chart_unique hdir (rescaled_closed h (i+1))
        (continuousOn_const.mul (rescaled_closed h i)) (hd (i+1))
        ((hd i).const_mul _) ?_
      intro x hx
      rw [rescaled_seam h _ hx.1.le,rescaled_seam h _ hx.1.le,hl (i+1) i,hrot]
    simpa only [rescaled_axis] using ha (chart_axis hdir.ne' (chartDir_norm k) hs)
  induction j using Fin.induction with
  | zero => simp [phase]
  | succ i ih =>
    have hj : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' (by simp [i.isLt])]
      rfl
    have ht := he i.castSucc
    rw [hj,ih,← mul_assoc,← phase_add] at ht
    rw [ht,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

end
end HeunSpectralTrees.LowRadial

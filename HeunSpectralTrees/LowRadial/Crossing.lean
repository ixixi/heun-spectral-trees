module

public import HeunSpectralTrees.LowRadial.RayPhase
public import HeunSpectralTrees.LowRadial.Labels

@[expose] public section

/-! # The crossing rule for a target indexed in a fresh turn -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k m : ℕ} {Q : Fin (k+1) → ℂ} {s p q : Fin (k+1)} {t : ℝ}

def jump (X : Fin (k+1) → ℝ) (p q : Fin (k+1)) (t : ℝ) : ℤ :=
  if 1-t*X p/X q < 0 then if q < p then 1 else -1 else 0

theorem side_line {b : ℂ} (hb : ‖b‖ = 1) (hr : Rays Q s m b)
    (p q : Fin (k+1)) (t : ℝ) :
    side Q (s+p) (s+q) t = ↑(1-t*lineX Q s m p/lineX Q s m q) := by
  have hn : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb];exact one_ne_zero)
  rw [side,exp_sub,lineX_eq hr,lineX_eq hr,mul_div_mul_left _ _ hn,← mul_div_assoc]
  push_cast
  rfl

theorem jump_same (ht : t ∈ Ioo (0:ℝ) 1)
    (h : 1-t*lineX Q s m p/lineX Q s m q < 0) :
    q ≠ p ∧ ((p.val < m) ↔ (q.val < m)) := by
  have hh := sub_neg.mp h
  constructor
  · intro e
    rw [e,mul_div_cancel_right₀ _ (lineX_nonzero _ _ _ _)] at hh
    exact ht.2.not_gt hh
  · have hp := (show (0:ℝ) < 1 from zero_lt_one).trans hh
    have ht' := ht.1
    have hpos (i : Fin (k+1)) : 0 < modulus Q s i := Real.exp_pos _
    unfold lineX at hp
    split_ifs at hp with a b b
    · exact iff_of_true a b
    · exact False.elim <| hp.not_ge <| div_nonpos_of_nonneg_of_nonpos
        (mul_pos ht' (hpos _)).le (neg_nonpos.mpr (hpos _).le)
    · exact False.elim <| hp.not_ge <| div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ht'.le (neg_nonpos.mpr (hpos _).le)) (hpos _).le
    exact iff_of_false a b

theorem sheet_line {b : ℂ} (hQ : Good Q) (hm : 1 ≤ m) (hm' : m ≤ k)
    (hb : ‖b‖ = 1) (hr : Rays Q s m b) (p q : Fin (k+1)) (ht : t ∈ Ioo (0:ℝ) 1) :
    sheet Q (s+p) (s+q) t = phase k (jump (lineX Q s m) p q t) *
      (↑(|1-t*lineX Q s m p/lineX Q s m q|^(-((k:ℝ)⁻¹))):ℂ) := by
  have he := side_line hb hr p q t
  unfold jump
  split_ifs with h h'
  · have hl := tilt_same hQ hm hm' hr (jump_same ht h).2
    rw [ite_eq_right (not_lt.mpr h'.le)] at hl
    exact sheet_upper he h hl
  · obtain ⟨hn,hs⟩ := jump_same ht h
    have hl := tilt_same hQ hm hm' hr hs
    rw [ite_eq_left (lt_of_le_of_ne (not_lt.mp h') (Ne.symm hn))] at hl
    exact sheet_lower he h hl
  · rw [phase_zero,one_mul]
    rcases (not_lt.mp h).eq_or_lt with hz|hz
    · have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [← hz,abs_zero,Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hk)),ofReal_zero]
      apply norm_eq_zero.mp
      rw [sheet_norm,he,← hz,ofReal_zero,norm_zero,Real.zero_rpow
        (neg_ne_zero.mpr (inv_ne_zero hk))]
    exact sheet_positive hQ he hz

end
end HeunSpectralTrees.LowRadial

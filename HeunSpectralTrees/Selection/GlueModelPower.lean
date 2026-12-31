module

public import HeunSpectralTrees.Selection.GlueModel

/-!
# Power identities for the two developed half-strips
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open scoped ComplexConjugate Real
open Bornology

variable {k : ℕ} {L : ℝ}

theorem bothTips_norm (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) :
    ‖bothTips k L i‖ = wedgeLength k L := by
  have h : ‖wedgeTip k L‖ = wedgeLength k L := by
    rw [wedgeTip,norm_mul,phase_one,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (wedgeLength_pos hk hl).le]
  cases i
  · exact h
  · exact (Complex.norm_conj _).trans h

theorem bothTips_ne (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) : bothTips k L i ≠ 0 :=
  norm_ne_zero_iff.mp ((bothTips_norm hk hl i).trans_ne (wedgeLength_pos hk hl).ne')

theorem bothTips_pow (hk : 2 ≤ k) (L : ℝ) (i : Bool) :
    bothTips k L i ^ k = wedgeTip k L ^ k := by
  cases i
  · rfl
  · have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have he : phase (flatGap k) ^ k = 1 := by
      rw [← phase_nat_mul,flatGap,mul_div_cancel₀ _ hn,phase,Complex.ofReal_mul,
        Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
    have hp := congrArg (· ^ k) (wedgeTip_angle k L)
    rw [mul_pow,he,one_mul] at hp
    exact hp

theorem modelMap_power (hk : 2 ≤ k) (L : ℝ) (i : Bool) (w : ℂ) :
    modelMap k L i w ^ (k-1) = (1 - w / bothTips k L i) ^ k := by
  have hn : (k:ℂ) - 1 ≠ 0 := by apply sub_ne_zero.mpr; exact_mod_cast
    (show k ≠ 1 by omega)
  rw [modelMap,← Complex.cpow_mul_nat,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one,
    Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,div_mul_cancel₀ _ hn,Complex.cpow_natCast]

theorem modelMap_zero (k : ℕ) (L : ℝ) (i : Bool) : modelMap k L i 0 = 1 := by
  simp [modelMap]

theorem modelMap_tip (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) :
    modelMap k L i (bothTips k L i) = 0 := by
  have he := modelMap_power hk L i (bothTips k L i)
  rw [div_self (bothTips_ne hk hl i),sub_self,zero_pow (show k ≠ 0 by omega)] at he
  exact eq_zero_of_pow_eq_zero he

theorem modelMap_escape (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) :
    Tendsto (modelMap k L i) (cobounded ℂ) (cobounded ℂ) := by
  have hd : Tendsto (fun z : ℂ ↦ z / bothTips k L i) (cobounded ℂ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa only [norm_div] using
      (tendsto_norm_cobounded_atTop.atTop_div_const (norm_pos_iff.mpr (bothTips_ne hk hl i)))
  have he := tendsto_norm_atTop_iff_cobounded.mpr ((tendsto_const_sub_cobounded (1:ℂ)).comp hd)
  have hp := (tendsto_pow_atTop (show k ≠ 0 by omega)).comp he
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop.2 (fun r ↦ ?_)
  filter_upwards [hp.eventually (eventually_ge_atTop (r^(k-1)))] with z hz
  by_contra! hh
  apply (pow_lt_pow_left₀ hh (norm_nonneg _) (show k-1 ≠ 0 by omega)).not_ge
  rw [← norm_pow,modelMap_power hk,norm_pow]
  exact hz

end HeunSpectralTrees.Selection

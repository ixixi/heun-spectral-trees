module

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import HeunSpectralTrees.Finite.HighSchwarzOnto

@[expose] public section

/-! # The conformal parameter on the first quadrant -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ} {w z : ℂ}

def quadrant : Set ℂ := {w | 0 < w.re ∧ 0 < w.im}

def quadLog (k : ℕ) (w : ℂ) := 2*log w/k

def quadExp (k : ℕ) (z : ℂ) := exp (k*z/2)

theorem quad_ne (hw : w ∈ quadrant) : w ≠ 0 := slitPlane_ne_zero (Or.inl hw.1)

theorem quadLog_maps (hk : 0 < k) : MapsTo (quadLog k) quadrant (slit k) := by
  intro w hw
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have ha : 0 < arg w := lt_of_le_of_ne (arg_nonneg_iff.mpr hw.2.le)
    (fun he => hw.2.ne' (arg_eq_zero_iff.mp he.symm).2)
  have hb := arg_lt_pi_div_two_iff.mpr (Or.inl hw.1)
  change (2*log w/k).im ∈ Ioo 0 (π/k)
  rw [← ofReal_natCast,div_ofReal_im,two_mul,add_im,log_im]
  exact ⟨by positivity,div_lt_div_of_pos_right (by linarith) h⟩

theorem quadExp_argument (hk : 0 < k) (hz : z ∈ slit k) :
    (k*z/2).im ∈ Ioo 0 (π/2) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by simp,div_ofReal_im,mul_im,natCast_im,natCast_re,
    zero_mul,add_zero]
  exact ⟨half_pos (mul_pos h hz.1),div_lt_div_of_pos_right ((lt_div_iff₀' h).mp hz.2)
    (by norm_num)⟩

theorem quadExp_maps (hk : 0 < k) : MapsTo (quadExp k) (slit k) quadrant := by
  intro z hz
  have h := quadExp_argument hk hz
  rw [quadrant,mem_ofPred_eq,quadExp,exp_re,exp_im]
  exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [h.1,Real.pi_pos],h.2⟩),mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,Real.pi_pos]))⟩

theorem quadLog_left (hk : 0 < k) (hw : w ∈ quadrant) :
    quadExp k (quadLog k w) = w := by
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [quadExp,quadLog,mul_div_cancel₀ _ h,mul_div_cancel_left₀ _ (by norm_num),exp_log (quad_ne hw)]

theorem quadLog_right (hk : 0 < k) (hz : z ∈ slit k) :
    quadLog k (quadExp k z) = z := by
  have h := quadExp_argument hk hz
  rw [quadLog,quadExp,log_exp (by linarith [h.1,Real.pi_pos]) (by linarith [h.2,Real.pi_pos])]
  field_simp [show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne']

theorem quadLog_bijective (hk : 0 < k) : BijOn (quadLog k) quadrant (slit k) := by
  refine ⟨quadLog_maps hk,?_,fun z hz => ⟨_,quadExp_maps hk hz,quadLog_right hk hz⟩⟩
  intro v hv w hw he
  exact (quadLog_left hk hv).symm.trans ((congrArg (quadExp k) he).trans (quadLog_left hk hw))

def quadrantMap (k : ℕ) (r : ℝ) := U k r ∘ quadLog k

theorem quadrant_bijective (hk : 2 < k) (hr : 0 < r) :
    BijOn (quadrantMap k r) quadrant (H k r) :=
  (U_bijective hk hr).comp (quadLog_bijective (by omega))

theorem quadrant_derivative (hk : 1 < k) (hr : 0 < r) (hw : w ∈ quadrant) :
    HasDerivAt (quadrantMap k r) (2*r/k*w^((2:ℂ)/k-1)*(1+w^2)^(-(k:ℂ)⁻¹)) w := by
  have h : 0 < k := by omega
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hz := quadLog_maps h hw
  have hd := (U_deriv hk hr hz).comp w (((hasDerivAt_id' w).clog (Or.inl hw.1)).const_mul 2
    |>.div_const (k:ℂ))
  have he : core k (quadLog k w) = 1+w^2 := by
    rw [core,quadLog,mul_div_cancel₀ _ hn,two_mul,exp_add,exp_log (quad_ne hw),sq]
  have he' : 1+w^2 ≠ 0 := he ▸ slitPlane_ne_zero (core_interior h hz)
  convert hd using 1 <;> try rfl
  rw [D,he,cpow_def_of_ne_zero (quad_ne hw),cpow_def_of_ne_zero he',mul_sub,mul_one,
    exp_sub,exp_log (quad_ne hw),quadLog,sub_eq_add_neg,exp_add,
    show log w * (2/k) = 2 * log w/k by ring,show log (1+w^2)*(-(k:ℂ)⁻¹) =
      -(log (1+w^2)/k) by ring]
  ring

end
end HeunSpectralTrees.Finite.High.Strip

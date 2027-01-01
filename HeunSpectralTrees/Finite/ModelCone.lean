module

public import HeunSpectralTrees.Finite.ModelSides
public import HeunSpectralTrees.Finite.ModelAngles
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! # Powers in the upper chart and the inverse branch on the upper half-plane -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex LowContact.Hull Selection Filter Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {L : ℝ} {w z : ℂ} (hk : 2 ≤ k) (hl : 0 < L)

theorem power_cont {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun z : ℂ => z^(b:ℂ)) {z | 0 ≤ z.im} := by
  intro z _
  by_cases hn : z = 0
  · subst z
    exact (continuousAt_cpow_const_of_re_pos (w := (b:ℂ)) (Or.inl le_rfl) hb).continuousWithinAt
  by_cases h : z.arg = π
  · have he := arg_eq_pi_iff.mp h
    have hc := continuousWithinAt_log_of_re_neg_of_im_zero he.1 he.2
    rw [ContinuousWithinAt,cpow_def_of_ne_zero hn]
    refine (continuous_exp.tendsto _ |>.comp (hc.tendsto.mul_const (b:ℂ))).congr' ?_
    filter_upwards [(eventually_ne_nhds hn).filter_mono nhdsWithin_le_nhds] with y hy
    exact (cpow_def_of_ne_zero hy _).symm
  exact (continuousAt_cpow_const (mem_slitPlane_iff_arg.mpr ⟨h,hn⟩)).continuousWithinAt

include hk hl

theorem tip_arg : (wedgeTip k L).arg = π/k := by
  obtain ⟨hp,hq⟩ := halfGap_bounds hk
  unfold wedgeTip Geometry.phase
  rw [arg_real_mul _ (wedgeLength_pos hk hl),arg_exp_mul_I,toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

theorem tip_ne : wedgeTip k L ≠ 0 :=
  fun e => (tip_pos hk hl).ne' (by rw [e,zero_im])

theorem closed_cone (h : w ∈ closure (modelHalf k L false)) :
    0 ≤ (1-w/wedgeTip k L).im ∧ (1-w/wedgeTip k L).arg*exponent k ≤ π := by
  rw [half_eq hk hl] at h
  have hw := (closed_upper_iff (tip_pos hk hl)).mp h
  refine ⟨hw.2.2,?_⟩
  have hp : 0 ≤ (wedgeTip k L*(1-w/wedgeTip k L)).im := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (tip_ne hk hl),sub_im]
    exact sub_nonneg.mpr hw.2.1
  have he := (cone_iff (tip_pos hk hl) hw.2.2).mp hp
  rw [tip_arg hk hl] at he
  exact (mul_le_mul_of_nonneg_right he (exponent_pos hk).le).trans_eq (aperture hk)

theorem upper_cone (h : w ∈ modelHalf k L false) :
    0 < (1-w/wedgeTip k L).im ∧ (1-w/wedgeTip k L).arg*exponent k < π := by
  rw [half_eq hk hl] at h
  have hw := (upper_iff (tip_pos hk hl)).mp h
  refine ⟨hw.2.2,?_⟩
  have hp : 0 < (wedgeTip k L*(1-w/wedgeTip k L)).im := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (tip_ne hk hl),sub_im]
    exact sub_pos.mpr hw.2.1
  have he := cone_lt (tip_pos hk hl) hw.2.2.le hp
  rw [tip_arg hk hl] at he
  exact (mul_lt_mul_of_pos_right he (exponent_pos hk)).trans_eq (aperture hk)

theorem tip_cut (h : w ∈ closure (modelHalf k L false)) :
    (1-w/wedgeTip k L).arg ≠ π := by
  have hu := (closed_cone hk hl h).2
  rw [← aperture hk] at hu
  exact ((le_of_mul_le_mul_right hu (exponent_pos hk)).trans_lt
    (sub_lt_self _ (halfGap_bounds hk).1)).ne

end
end HeunSpectralTrees.Finite.Model

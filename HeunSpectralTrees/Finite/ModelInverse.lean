module

public import HeunSpectralTrees.Finite.ModelBasic

@[expose] public section

/-! # Recovering the upper sheet from its principal root -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex Selection LowContact.Hull
open scoped ComplexConjugate Real

noncomputable section

variable {k : ℕ} {L : ℝ} {w z : ℂ}

def root (k : ℕ) (z : ℂ) := z^(((exponent k)⁻¹:ℝ):ℂ)

theorem root_cone (hk : 2 ≤ k) (hz : 0 ≤ z.im) :
    0 ≤ (root k z).im ∧ (root k z).arg ≤ π-π/k ∧
    (root k z)^(exponent k:ℂ) = z := by
  have hp := exponent_pos hk
  have hn := inv_pos.mpr hp
  have hu : z.arg * (exponent k)⁻¹ ≤ π-π/k := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp,aperture hk]
    exact arg_le_pi _
  have hu' := hu.trans (sub_le_self π (halfGap_bounds hk).1.le)
  have he : (root k z).arg = z.arg * (exponent k)⁻¹ := real_power_arg hn hz hu'
  refine ⟨arg_nonneg_iff.mp (he.symm ▸ mul_nonneg (arg_nonneg_iff.mpr hz) hn.le),
    he.trans_le hu,?_⟩
  simpa only [root,inv_inv] using real_power_inv hn hz hu'

theorem unfold_value {T : ℂ} (hn : T ≠ 0) (w : ℂ) :
    T*(1-w/T) = T-w := by rw [mul_sub,mul_one,mul_div_cancel₀ _ hn]

theorem upper_image (hk : 2 ≤ k) (hl : 0 < L) (hz : 0 ≤ z.im) :
    z ∈ modelMap k L false '' modelSide k L false ↔
       (wedgeTip k L * root k z).im < (wedgeTip k L).im := by
  let T := wedgeTip k L
  have hn : T ≠ 0 := tip_ne hk hl
  have ht : 0 < T.im := tip_pos hk hl
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [root,inverse_upper hk hl hv.1,unfold_value hn,sub_im]
    have ha := hv.1
    rw [half_eq hk hl] at ha
    exact sub_lt_self _ (lt_of_le_of_ne ((closed_upper_iff ht).mp ha).1 (Ne.symm hv.2))
  intro h
  obtain ⟨ha,hb,hc⟩ := root_cone hk hz
  rw [← tip_arg hk hl] at hb
  have hp := (cone_iff ht ha).mpr hb
  let v := T-T*root k z
  have hv : 1-v/T = root k z := by
    rw [show v = T-T*root k z by rfl,sub_div,div_self hn,mul_div_cancel_left₀ _ hn]
    ring
  have hi : 0 < v.im := sub_pos.mpr h
  have hs : v.im ≤ T.im := sub_le_self _ hp
  refine ⟨v,⟨?_,hi.ne'⟩,?_⟩
  · rw [half_eq hk hl]
    exact (closed_upper_iff ht).mpr ⟨hi.le,hs,hv.symm ▸ ha⟩
  change (1-v/T)^(exponent k:ℂ) = z
  rw [hv,hc]

end
end HeunSpectralTrees.Finite.Model

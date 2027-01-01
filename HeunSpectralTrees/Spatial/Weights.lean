module

public import HeunSpectralTrees.Spatial.Denominator
public import HeunSpectralTrees.Spatial.Pair

@[expose] public section

/-! # The pointwise comparison with the profile -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Finite.High

noncomputable section

def weight {k : ℕ} (x : Profile k) (a m l : ℝ) := l*(mass x*a/m)

variable {k : ℕ} {x : Profile k} {a m l u : ℝ}

theorem weight_nonneg (x : Profile k) (ha : 0 ≤ a) (hm : 0 < m) (hl : 0 ≤ l) :
    0 ≤ weight x a m l :=
  mul_nonneg hl (div_nonneg (mul_nonneg (mul_nonneg x.hp.le x.hH.le) ha) hm.le)

theorem weight_small (ha : 0 ≤ a) (hm : 0 < m) (hl : l ≤ 1) (hu : 0 < u)
    (hb : u*x.H ≤ m) : weight x a m l ≤ x.p*a/u := by
  have hh : 0 < mass x := mul_pos x.hp x.hH
  refine (mul_le_of_le_one_left (div_nonneg (mul_nonneg hh.le ha) hm.le) hl).trans ?_
  rw [div_le_div_iff₀ hm hu]
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg x.hp.le ha)]

theorem weight_cap (ha : 0 ≤ a) (hm : 0 < m) (hl : l ≤ 1) (hu : a ≤ u)
    (hb : u*tailScale k x.R ≤ m) : weight x a m l ≤ x.p*x.D := by
  have hR : 0 < x.R*invN k := mul_pos x.hR (range_order x.hk).1
  have ht : 0 < tailScale k x.R := by unfold tailScale; linarith [x.hH,x.hD]
  have hh : 0 < mass x := mul_pos x.hp x.hH
  have h₀ := (mul_le_mul_of_nonneg_right hu ht.le).trans hb
  refine (mul_le_of_le_one_left (div_nonneg (mul_nonneg hh.le ha) hm.le) hl).trans ?_
  calc
    _ ≤ mass x / tailScale k x.R := by
      rw [div_le_div_iff₀ hm ht]
      linarith only [mul_le_mul_of_nonneg_left h₀ hh.le]
    _ ≤ _ := by
      rw [div_le_iff₀ ht]
      unfold mass
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ x.hp.le
      unfold Profile.D tailScale
      linarith only [mul_nonneg hR.le (sub_nonneg.mpr x.hD)]

theorem pointwise_norm (x : Profile k) {a b L M T w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ x.p*x.D) (hb' : b ≤ x.p*x.D)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hL' : L ≤ 2) (hM' : M ≤ 2)
    (hd : T ≤ pairBound) (hw : w^2 = pair a b L M T)
    (r : Fin 6) (hr : (constants r).HasOrder k) :
    w ≤ (x.datum r hr).W := by
  have hu := ha.trans ha'
  have he := norm_le hu (hw.le.trans (pair_le ha hb ha' hb' hL hM hL' hM' hd))
  rw [← mul_assoc] at he
  exact he

end
end HeunSpectralTrees.Spatial

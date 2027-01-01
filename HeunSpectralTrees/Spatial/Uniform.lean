module

public import HeunSpectralTrees.Spatial.RightTail
public import HeunSpectralTrees.Spatial.Primitive
public import HeunSpectralTrees.Spatial.Price

@[expose] public section

/-! # Uniform tail and cutoff bounds for all k at least 32 -/

namespace HeunSpectralTrees.Spatial

open Set
open HeunSpectralTrees.Finite.High

noncomputable section

variable {k : ℕ} {x r v : ℝ}

theorem unit_normalized (hk : 32 ≤ k) (hx : x ∈ Icc 0 1) :
    normalized k (7/8) x ≤ 1265/1000 := by
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
  have hN : x < (k:ℝ)+1 := by linarith [hx.2]
  have hd : 32/33 ≤ tailScale k x := by
    unfold tailScale invN
    rw [← mul_div_assoc, mul_one]
    have hh : x/((k:ℝ)+1) ≤ 1/33 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hx.2]
    linarith
  have ha := tail_anti (by norm_num : (0:ℝ) ≤ 7/8) le_rfl hx.1 hN.le
  have ht := total_tail (show 5 ≤ k by omega)
  unfold normalized
  rw [div_le_iff₀ (sq_pos_of_pos (scale_pos hN))]
  nlinarith

theorem uniform_normalized (hk : 32 ≤ k) (hx : x ∈ Ico 0 ((k:ℝ)+1)) :
    normalized k (7/8) x ≤ 1265/1000 := by
  rcases le_total x 1 with h|h
  · exact unit_normalized hk ⟨hx.1,h⟩
  · exact (normalized_mono (by omega) (by norm_num) le_rfl h hx.2).trans
      (unit_normalized hk ⟨by norm_num,le_rfl⟩)

theorem uniform_far (hk : 32 ≤ k) (hx : x < (k:ℝ)+1) (h : ((k:ℝ)+1)/3 ≤ x) :
    normalized k (7/8) x ≤ 31/100 := by
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 5 ≤ k := by omega
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 ≤ x := by linarith
  have he : (0:ℝ) ≤ 7/8 := by norm_num
  have hQ := qStar_pos k he hx₀
  have h₁ : 468/1000*x^2 ≤ qStar k (7/8) x := by
    unfold qStar B J
    rw [min_eq_right hx']
    have htx := mul_le_mul_of_nonneg_left (tent_unit hk₀ hx') hx₀
    nlinarith [show 11 ≤ x by linarith]
  have h₂ : 468/1000*((k:ℝ)+1)^2 ≤ 9*qStar k (7/8) x := by
    nlinarith [mul_nonneg (show 0 ≤ 3*x-((k:ℝ)+1) by linarith)
      (show 0 ≤ 3*x+((k:ℝ)+1) by linarith)]
  refine (normalized_cap hk₀ he ⟨hx',hx⟩).trans ?_
  unfold P
  have hk₁ : (0:ℝ) < k := by linarith
  field_simp
  nlinarith only [h₂, mul_le_mul_of_nonneg_right hk' hQ.le,hQ]

theorem shift_uniform (hk : 32 ≤ k) : shift k ≤ 12/100000 := by
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  unfold shift
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow_le_pow_left₀ (by norm_num) hk' 3]

theorem uniform_pair (hk : 32 ≤ k) (hr : r ∈ Ico 0 ((k:ℝ)+1))
    (hv : v ∈ Ico r ((k:ℝ)+1)) :
    cutValue k (7/8) 2 r v ≤ 2*(1265/1000)+(884/1000)*(1265/1000) := by
  have hv' : v ∈ Ico 0 ((k:ℝ)+1) := ⟨hr.1.trans hv.1,hv.2⟩
  have h₁ := uniform_normalized hk hr
  have h₂ := uniform_normalized hk hv'
  have h₃ := normalized_nonneg (by norm_num : (0:ℝ) ≤ 7/8) hv'
  have hd := scale_pos hv.2
  have hr' := scale_pos hr.2
  have h₄ : tailScale k v ≤ tailScale k v / tailScale k r := by
    rw [le_div_iff₀ hr']
    exact mul_le_of_le_one_right hd.le (scale_le_one k hr.1)
  unfold cutValue peak pairBound
  apply add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  rcases le_total v (((k:ℝ)+1)/3) with h|h
  · have hc : 2/3 ≤ tailScale k v := by
      unfold tailScale invN
      rw [← mul_div_assoc, mul_one]
      linarith [(div_le_iff₀ (show 0 < (k:ℝ)+1 by positivity)).mpr
        (show v ≤ 1/3*((k:ℝ)+1) by linarith)]
    exact mul_le_mul (by linarith) h₂ h₃ (by norm_num)
  · have hc := uniform_far hk hv.2 h
    nlinarith only [hc, mul_nonneg ((hd.le.trans h₄)) h₃]

theorem uniform_cutoffs (hk : 32 ≤ k) : CutBound k (7/8) 2 (rowPrice 5) := by
  have hs := shift_uniform hk
  constructor
  · intro r hr
    rw [rowPrice]
    linarith only [hs,uniform_normalized hk hr]
  · intro r hr v hv
    rw [rowPrice]
    linarith only [hs,uniform_pair hk hr hv]

end
end HeunSpectralTrees.Spatial

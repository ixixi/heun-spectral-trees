module

public import HeunSpectralTrees.Finite.ModelCone
public import HeunSpectralTrees.Finite.PhysicalTop

@[expose] public section

/-! # Reflection and strict separation of the open chart images -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex LowContact.Hull Selection
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {L : ℝ} {w z : ℂ} (hk : 2 ≤ k) (hl : 0 < L)

theorem upper_def (k : ℕ) (L : ℝ) (w : ℂ) :
    modelMap k L false w = (1-w/wedgeTip k L)^((exponent k:ℝ):ℂ) := rfl

theorem reflect_closed {w : ℂ} :
    w ∈ closure (modelHalf k L true) ↔ conj w ∈ closure (modelHalf k L false) := by
  change w ∈ closure (conj '' modelHalf k L false) ↔ _
  rw [closure_conj]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [conj_conj]
  exact fun h => ⟨_,h,conj_conj _⟩

theorem reflect_side {w : ℂ} :
    w ∈ modelSide k L true ↔ conj w ∈ modelSide k L false := by
  simp only [modelSide,mem_inter_iff,reflect_closed,mem_ofPred_eq,conj_im,neg_ne_zero]

include hk hl

theorem reflect_map (h : w ∈ closure (modelHalf k L false)) :
    modelMap k L true (conj w) = conj (modelMap k L false w) := by
  change (1-conj w/conj (wedgeTip k L))^((exponent k:ℝ):ℂ) = _
  rw [← map_div₀,← map_one (starRingEnd ℂ),← map_sub,conj_cpow _ _ (tip_cut hk hl h),
    conj_ofReal]
  rfl

theorem map_im (h : w ∈ closure (modelHalf k L false)) :
    0 ≤ (modelMap k L false w).im := by
  obtain ⟨hp,hq⟩ := closed_cone hk hl h
  rw [upper_def,← arg_nonneg_iff,real_power_arg (exponent_pos hk) hp hq]
  exact mul_nonneg (arg_nonneg_iff.mpr hp) (exponent_pos hk).le

theorem open_im (h : w ∈ modelHalf k L false) :
    0 < (modelMap k L false w).im := by
  obtain ⟨hp,hq⟩ := upper_cone hk hl h
  have hn : 1-w/wedgeTip k L ≠ 0 := fun e => hp.ne' (by rw [e,zero_im])
  rw [upper_def,cpow_ofReal_im]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos (arg_pos hp) (exponent_pos hk)) hq)

theorem map_im_lower (h : w ∈ closure (modelHalf k L true)) :
    (modelMap k L true w).im ≤ 0 := by
  have hh := reflect_map hk hl (reflect_closed.mp h)
  rw [conj_conj] at hh
  rw [hh,conj_im]
  exact neg_nonpos.mpr (map_im hk hl (reflect_closed.mp h))

theorem open_im_lower (h : w ∈ modelHalf k L true) :
    (modelMap k L true w).im < 0 := by
  change w ∈ conj '' modelHalf k L false at h
  obtain ⟨z,hz,rfl⟩ := h
  rw [reflect_map hk hl (subset_closure hz),conj_im]
  exact neg_lt_zero.mpr (open_im hk hl hz)

theorem separate (i : Bool) (ha : w ∈ modelHalf k L i)
    (hb : z ∈ closure (modelHalf k L (!i))) :
    modelMap k L i w ≠ modelMap k L (!i) z := by
  cases i
  · exact fun he => (map_im_lower hk hl hb).not_gt (he ▸ open_im hk hl ha)
  exact fun he => (map_im hk hl hb).not_gt (he ▸ open_im_lower hk hl ha)

theorem inverse_upper (h : w ∈ closure (modelHalf k L false)) :
    modelMap k L false w ^ (((exponent k)⁻¹:ℝ):ℂ) = 1-w/wedgeTip k L :=
  real_power_inv (exponent_pos hk) (closed_cone hk hl h).1 (closed_cone hk hl h).2

theorem injective_upper : InjOn (modelMap k L false) (closure (modelHalf k L false)) := by
  intro x hx y hy he
  have hh := inverse_upper hk hl hx
  rw [he,inverse_upper hk hl hy] at hh
  have hv : x/wedgeTip k L = y/wedgeTip k L := by linear_combination hh
  field_simp [tip_ne hk hl] at hv
  exact hv

theorem injective (i : Bool) : InjOn (modelMap k L i) (closure (modelHalf k L i)) := by
  cases i
  · exact injective_upper hk hl
  intro x hx y hy he
  have ha := reflect_closed.mp hx
  have hb := reflect_closed.mp hy
  have h₁ := reflect_map hk hl ha
  have h₂ := reflect_map hk hl hb
  rw [conj_conj] at h₁ h₂
  rw [h₁,h₂] at he
  exact (starRingEnd ℂ).injective (injective_upper hk hl ha hb ((starRingEnd ℂ).injective he))

end
end HeunSpectralTrees.Finite.Model

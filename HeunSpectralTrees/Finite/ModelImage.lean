module

public import HeunSpectralTrees.Finite.ModelInverse
public import HeunSpectralTrees.Finite.ModelMap

@[expose] public section

/-! # The full model image as a strict inequality for a continuous function -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex Selection
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {L : ℝ} {z : ℂ}

def fold (z : ℂ) : ℂ := (z.re:ℂ) + (↑|z.im| : ℂ)*I

theorem fold_cont : Continuous fold := by unfold fold; fun_prop

theorem fold_upper (h : 0 ≤ z.im) : fold z = z := by
  rw [fold,abs_of_nonneg h,re_add_im]

theorem fold_lower (h : z.im ≤ 0) : fold z = conj z := by
  apply Complex.ext <;> simp [fold,abs_of_nonpos h]

theorem fold_nonneg (z : ℂ) : 0 ≤ (fold z).im := by simp [fold]

theorem inverse_cont (hk : 2 ≤ k) : Continuous (fun z => root k (fold z)) :=
  (power_cont (inv_pos.mpr (exponent_pos hk))).comp_continuous fold_cont fold_nonneg

theorem folded_image (hk : 2 ≤ k) (hl : 0 < L) :
    z ∈ ⋃ i : Bool, modelMap k L i '' modelSide k L i ↔
      fold z ∈ modelMap k L false '' modelSide k L false := by
  constructor
  · intro h
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp h
    cases i
    · rw [fold_upper (map_im hk hl hx.1)]
      exact ⟨x,hx,rfl⟩
    rw [fold_lower (map_im_lower hk hl hx.1)]
    have hv := reflect_side.mp hx
    refine ⟨_,hv,?_⟩
    have he := reflect_map hk hl hv.1
    rw [conj_conj] at he
    rw [he,conj_conj]
  intro h
  rcases le_total 0 z.im with hh|hh
  · rw [fold_upper hh] at h
    exact mem_iUnion.mpr ⟨false,h⟩
  rw [fold_lower hh] at h
  obtain ⟨x,hx,he⟩ := h
  refine mem_iUnion.mpr ⟨true,conj x,?_,?_⟩
  · rwa [reflect_side,conj_conj]
  rw [reflect_map hk hl hx.1,he,conj_conj]

theorem image_open (hk : 2 ≤ k) (hl : 0 < L) :
    IsOpen (⋃ i : Bool, modelMap k L i '' modelSide k L i) := by
  have he : (⋃ i : Bool, modelMap k L i '' modelSide k L i) =
    {z | (wedgeTip k L * root k (fold z)).im < (wedgeTip k L).im} :=
    Set.ext fun z => (folded_image hk hl).trans (upper_image hk hl (fold_nonneg z))
  rw [he]
  exact isOpen_lt (continuous_im.comp (continuous_const.mul (inverse_cont hk))) continuous_const

end
end HeunSpectralTrees.Finite.Model

module

public import HeunSpectralTrees.Finite.ModelRegular
public import HeunSpectralTrees.Finite.ModelBoundary

@[expose] public section

/-! # The real edge has no preimage inside either sheet -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex Selection
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {L : ℝ} {w : ℂ} {s : ℝ} (hk : 2 ≤ k) (hl : 0 < L)

include hk hl

theorem base_avoid (i j : Bool) (ha : w ∈ modelSide k L i) (hs : 0 ≤ s) :
    modelMap k L i w ≠ modelMap k L j s := by
  intro he
  have hb (b : Bool) := (model_base hk hl b s).mpr hs
  have hx := reflect_map hk hl (hb false)
  rw [conj_ofReal] at hx
  have hn : w ≠ s := fun e => ha.2 (by rw [e,ofReal_im])
  apply hn
  apply injective hk hl i ha.1 (hb i)
  cases i <;> cases j
  · exact he
  · have hu := map_im hk hl ha.1
    have hd := map_im_lower hk hl (hb true)
    rw [he] at hu
    rw [he,hx]
    rw [hx,conj_im] at hu hd
    exact Complex.ext rfl (by rw [conj_im]; linarith)
  · have hu := map_im hk hl (hb false)
    have hd := map_im_lower hk hl ha.1
    rw [he] at hd
    rw [he,hx]
    exact Complex.ext rfl (by rw [conj_im]; linarith)
  exact he

end
end HeunSpectralTrees.Finite.Model

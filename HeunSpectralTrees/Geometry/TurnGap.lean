module

public import HeunSpectralTrees.Geometry.RaySum
public import HeunSpectralTrees.Geometry.CircularOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The index sum for a pair of rays -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology Real

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ δ : ℝ → ℂ} {a b c d : ℝ}
    {ξ : Fin (k+1) → ℂ} {f g : Fin (k+1) → ℝ}

theorem IsShortestRay.rootTurns (hγ : IsShortestRay k Q t γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (ht : Q.eval t ≠ 0) (hξ : Q.roots = ↑(List.ofFn ξ)) :
    ∃ f : Fin (k+1) → ℝ, ∀ i, RayTurn γ (ξ i) (f i) := by
  have h : ∀ i, ∀ s, γ s ≠ ξ i := by
    intro i s he
    have h₁ : Q.eval (γ s) ≠ 0 := by
      rcases le_or_gt s 0 with hs|hs
      · rw [hγ.1 _ hs]
        exact ht
      · exact (hγ.regular hk hd hm hs).2
    apply h₁
    rw [← rootPolynomial_of_monic hQ hξ,eval_rootPolynomial]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr he)
  choose f hf using fun i => hγ.exists_rayTurn hk hd hQ hm (h i)
  exact ⟨f,hf⟩

theorem RadialAngles.turn_gap (hA : RadialAngles γ t a b) (hC : RadialAngles δ t c d)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hξ : Q.roots = ↑(List.ofFn ξ))
    (hf : ∀ i, RayTurn γ (ξ i) (f i)) (hg : ∀ i, RayTurn δ (ξ i) (g i)) :
    ∑ i, ((b-d-(f i-g i))/(2*π)) = (k+1:ℝ)*(a-c)/(2*π) := by
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_sub_distrib,
    hA.rayTurn_sum hγ hk hd hQ hm hξ hf,hC.rayTurn_sum hδ hk hd hQ hm hξ hg,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem RadialAngles.exists_turn_difference (hA : RadialAngles γ t a b)
    (hC : RadialAngles δ t c d) (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (hf : ∀ i, RayTurn γ (ξ i) (f i))
    (hg : ∀ i, RayTurn δ (ξ i) (g i)) (h : c < a) :
    ∃ i, f i - g i < b-d := by
  have hp : 0 < ∑ i, ((b-d-(f i-g i))/(2*π)) := by
    rw [hA.turn_gap hC hγ hδ hk hd hQ hm hξ hf hg]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr h)) Real.two_pi_pos
  by_contra! he
  exact hp.not_ge (Finset.sum_nonpos (fun i _ =>
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he i)) Real.two_pi_pos.le))

end HeunSpectralTrees.Geometry

module

public import HeunSpectralTrees.Main.RayGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Decay of the reciprocal metric times the rational term -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Bornology

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {ξ : Fin (k+1) → ℂ} {F : ℂ → ℂ}

theorem linear_at_cobounded (a : ℂ) :
    Tendsto (fun z => (z-a)/z) (cobounded ℂ) (𝓝 1) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_inv]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have h := (hi.const_mul a).const_sub 1
  rw [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [isBounded_singleton (x := (0:ℂ))] with z hz
  have hn : z ≠ 0 := hz
  field_simp

theorem monic_at_cobounded (hξ : Q.roots = ↑(List.ofFn ξ)) (hQ : Q.Monic) :
    Tendsto (fun z => Q.eval z/z^(k+1)) (cobounded ℂ) (𝓝 1) := by
  have h := tendsto_finsetProd Finset.univ fun i _ => linear_at_cobounded (ξ i)
  simp only [Finset.prod_const_one] at h
  refine h.congr fun z => ?_
  rw [←rootPolynomial_of_monic hQ hξ,eval_rootPolynomial,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem multiplier_rescale (hk : 1 < k) (ht : z ≠ t) (hz : z ≠ 0) (Q : ℂ[X]) (D : ℂ → ℂ) :
    (‖z-t‖ * ‖multiplier k Q t D z‖)^k =
      ‖(z-t)/z‖^(k-2) * ‖Q.eval z/z^(k+1)‖^2 * ‖z^3 * D z‖^k := by
  rw [multiplier_scaled hk ht, norm_div, norm_div, norm_pow,norm_mul,norm_pow,
    mul_pow,div_pow,div_pow,div_mul_div_comm,← pow_mul,← pow_mul,← pow_add,
    show k-2+(k+1)*2=3*k by omega]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp

theorem multiplier_far (hk : 1 < k) (hξ : Q.roots = ↑(List.ofFn ξ)) (hQ : Q.Monic)
    (ht : F t = 0) (hs : (∑ j, F (ξ j)) = 0) (hl : (∑ j, ξ j * F (ξ j)) = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in cobounded ℂ,
      ‖z-t‖ * ‖multiplier k Q t (rationalPart ξ t F) z‖ ≤ B := by
  let b := (∑ j, (ξ j)^2 * F (ξ j))/(k:ℂ)
  let D := rationalPart ξ t F
  have h := (((linear_at_cobounded t).norm.pow (k-2)).mul
    ((monic_at_cobounded hξ hQ).norm.pow 2)).mul ((neutral_decay ht hs hl).norm.pow k)
  simp only [norm_one,one_pow,one_mul] at h
  refine ⟨‖b‖^k + 1,by positivity,?_⟩
  filter_upwards [h.eventually (ge_mem_nhds (lt_add_one _)),isBounded_singleton (x := t),
      isBounded_singleton (x := (0:ℂ))] with z hz hn hw
  have ha := multiplier_rescale hk (show z ≠ t from hn) (show z ≠ 0 from hw) Q D
  by_cases h' : ‖z-t‖ * ‖multiplier k Q t D z‖ ≤ 1
  · exact h'.trans (le_add_of_nonneg_left (by positivity))
  exact (le_self_pow₀ (le_of_not_ge h') (by omega : k ≠ 0)).trans (ha.le.trans hz)

end HeunSpectralTrees.Energy

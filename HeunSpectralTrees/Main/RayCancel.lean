module

public import HeunSpectralTrees.Main.RayResidue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Neutral sums of rays -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Bornology

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ}

def weightedField (Γ : ι → ℝ → ℂ) (c : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, c i * rayField (Γ i) z

theorem neutral_cancellation (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (hc : ∑ i, c i = 0)
    (ht : weightedField Γ c t = 0) :
    (∑ j, weightedField Γ c (ξ j)) = 0 ∧
    (∑ j, ξ j * weightedField Γ c (ξ j)) = 0 := by
  unfold weightedField at ht ⊢
  constructor
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun i => zeroth_residue (hγ i) hk hd hQ hm hq hξ]
    exact ht
  · simp_rw [Finset.mul_sum,mul_left_comm (ξ _) (c _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,fun i => first_residue (hγ i) hk hd hQ hm hq hξ,
      mul_add,mul_left_comm (c _) t]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hc,ht,zero_mul,mul_zero,add_zero]

theorem neutral_expansion {F : ℂ → ℂ} (ht : F t = 0) (hs : (∑ j, F (ξ j)) = 0)
    (hl : (∑ j, ξ j * F (ξ j)) = 0) (hz : ∀ j, z ≠ ξ j) :
    z^2 * rationalPart ξ t F z = (∑ j, (ξ j)^2 * F (ξ j)/(z-ξ j))/(k:ℂ) := by
  have h (j : Fin (k+1)) :
      z^2 * (F (ξ j)/(z-ξ j)) = z * F (ξ j) + ξ j * F (ξ j) + (ξ j)^2 * F (ξ j)/(z-ξ j) := by
    have h' := sub_ne_zero.mpr (hz j)
    field_simp
    ring
  rw [rationalPart,ht,zero_div,sub_zero,← mul_div_assoc,Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,hs,hl,mul_zero,
    add_zero,zero_add]

theorem neutral_decay {F : ℂ → ℂ} (ht : F t = 0) (hs : (∑ j, F (ξ j)) = 0)
    (hl : (∑ j, ξ j * F (ξ j)) = 0) :
    Tendsto (fun z => z^3 * rationalPart ξ t F z) (cobounded ℂ)
      (𝓝 ((∑ j, (ξ j)^2 * F (ξ j))/(k:ℂ))) := by
  have he : ∀ᶠ z : ℂ in cobounded ℂ, ∀ i, z ≠ ξ i := by
    rw [eventually_all]
    exact fun i => (isBounded_singleton (x := ξ i))
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_inv]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have h (j : Fin (k+1)) : Tendsto (fun z : ℂ => z * ((ξ j)^2 * F (ξ j)/(z-ξ j)))
      (cobounded ℂ) (𝓝 ((ξ j)^2 * F (ξ j))) := by
    have hu := (hi.const_mul (ξ j)).const_sub 1
    rw [mul_zero,sub_zero] at hu
    have hh := tendsto_const_nhds (x := (ξ j)^2 * F (ξ j)) |>.div hu one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [(isBounded_singleton (x := (0:ℂ)))] with z hz
    have hz' : z ≠ 0 := hz
    dsimp only [Pi.div_apply]
    rw [show 1 - ξ j * z⁻¹ = (z-ξ j)/z by field_simp]
    rw [div_div_eq_mul_div]
    ring
  refine (tendsto_finsetSum Finset.univ (fun j _ => h j) |>.div_const (k:ℂ)).congr' ?_
  filter_upwards [he] with z hz
  rw [show z^3 = z * z^2 by ring,mul_assoc, neutral_expansion ht hs hl hz,← mul_div_assoc,
    Finset.mul_sum]

end HeunSpectralTrees.Energy

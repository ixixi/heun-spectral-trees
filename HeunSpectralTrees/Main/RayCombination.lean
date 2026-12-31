module

public import HeunSpectralTrees.Main.RayCancel
public import HeunSpectralTrees.Main.RayDistribution
import Mathlib.Tactic.Ring

/-! # The distributional identity for arbitrary finite charges -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ} {φ : ℂ → ℂ}

def transposeTest (k : ℕ) (Q : ℂ[X]) (t : ℂ) (φ : ℂ → ℂ) (z : ℂ) :=
  connection k Q t z * φ z + holTest φ z / 2

theorem transpose_integral {γ : ℝ → ℂ} (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ)
    (hs : ∀ z ∈ tsupport φ, z ≠ t ∧ Q.eval z ≠ 0) :
    Integrable (fun z => rayField γ z * transposeTest k Q t φ z) volume ∧
    (∫ z, rayField γ z * transposeTest k Q t φ z) =
      (∫ z, rayField γ z * (connection k Q t z * φ z)) +
      (∫ z, rayField γ z * holTest φ z) / 2 := by
  obtain ⟨hC,hP⟩ := holTest_regular hc hp
  have hi := (field_fubini hγ hk hd hQ hm hq (φ := fun z => connection k Q t z * φ z)
    hc.mul_left (connection_continuous k hp.continuous hs)).1
  have hj := (field_fubini hγ hk hd hQ hm hq hC hP).1
  simp_rw [transposeTest,mul_add,← mul_div_assoc]
  exact ⟨hi.add (hj.div_const _),by rw [integral_add hi (hj.div_const _),integral_div]⟩

theorem weighted_integral (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (c : ι → ℂ) (hc : HasCompactSupport φ) (hp : Continuous φ) :
    Integrable (fun z => weightedField Γ c z * φ z) volume := by
  unfold weightedField
  simp_rw [Finset.sum_mul,mul_assoc]
  exact integrable_finsetSum _ (fun i _ =>
    (field_fubini (hγ i) hk hd hQ hm hq hc hp).1.const_mul _)

theorem pairing_weighted (ξ : Fin (k+1) → ℂ) (t : ℂ) (Γ : ι → ℝ → ℂ)
    (c : ι → ℂ) (G : ℂ → ℂ) :
    pairing ξ t (weightedField Γ c) G = ∑ i, c i * pairing ξ t (rayField (Γ i)) G := by
  unfold pairing weightedField
  simp_rw [Finset.sum_mul,mul_assoc,← mul_div_assoc, mul_sub,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_div,Finset.sum_sub_distrib]

theorem weighted_distribution (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (c : ι → ℂ)
    (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ)
    (hs : ∀ z ∈ tsupport φ, z ≠ t ∧ Q.eval z ≠ 0) :
    (∫ z, rationalPart ξ t (weightedField Γ c) z * φ z) +
      (∫ z, weightedField Γ c z * transposeTest k Q t φ z) =
      (Real.pi:ℂ) * ∑ i, c i * ∫ s in Ioi (0:ℝ), source (Γ i) φ s := by
  have h (i : ι) := transpose_integral (hγ i) hk hd hQ hm hq hc hp hs
  rw [(pairing_integral ξ t _ hc hp.continuous).2,pairing_weighted]
  unfold weightedField
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (h i).1.const_mul (c i)),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,← mul_add,(h i).2,← add_assoc,
    ← (pairing_integral ξ t (rayField (Γ i)) hc hp.continuous).2,
    ray_distribution (hγ i) hk hd hQ hm hq hξ hc hp hs,mul_left_comm]

end HeunSpectralTrees.Energy

module

public import HeunSpectralTrees.Selection.RankTest
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Independence of the ray integrals once each component contains a root
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ}
  {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ}

theorem rayCombination_coeff_zero (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0)
    (h₀ : ∀ᵐ z ∂volume, rayCombination Γ c z = 0) (i : ι) : c i = 0 := by
  classical
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  obtain ⟨p,hp,hc,ho,hpos⟩ := ray_isolating_test hγ hinj hk hd hQ hm i
  have h (j : ι) := rayMoment_test (hγ j) hk hd hQ hm
    (rank_root_off_ray (hγ j) hk hm ht 0) hp hc
  have he : (∫ z, ∑ j, c j * (rayMoment (Γ j) z * barTest p z)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h₀] with z hz
    simpa only [rayCombination,Finset.sum_mul,mul_assoc,zero_mul,Pi.zero_apply] using
      congrArg (· * barTest p z) hz
  rw [integral_finsetSum _ (fun j _ ↦ (h j).1.const_mul (c j))] at he
  simp only [integral_const_mul, fun j ↦ (h j).2] at he
  rw [Finset.sum_eq_single i] at he
  · exact (mul_eq_zero.mp he).resolve_right (Complex.ofReal_ne_zero.mpr
      (mul_pos (by positivity) hpos).ne')
  · intro j _ hji
    simp [ho j hji]
  · simp

theorem rayMoments_linearIndependent
    (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0)
    (hroot : ∀ w ∈ rayComplement Γ, ∃ j, ξ j ∈ connectedComponentIn (rayComplement Γ) w) :
    LinearIndependent ℂ (fun i j ↦ rayMoment (Γ i) (ξ j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let : Nonempty ι := ⟨i⟩
  have hξ (j : Fin (k+1)) : rayCombination Γ c (ξ j) = 0 := by
    simpa only [rayCombination,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      using congrFun hc j
  apply rayCombination_coeff_zero hγ hinj hk hm ht _ i
  filter_upwards [ae_rayComplement hγ hk (natDegree_rootPolynomial ξ) hm] with w hw
  obtain ⟨j,hj⟩ := hroot w hw
  exact zero_invariant_on_component hγ hk hm ht hξ hw hj

end HeunSpectralTrees.Selection

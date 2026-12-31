module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The uniform angular variable on the k-th roots of unity -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Polynomial Filter Set
open scoped Topology Real ENNReal

variable {k : ℕ}

def rootDirections (k : ℕ) : Finset ℂ := nthRootsFinset k (1 : ℂ)
def directionLaw (k : ℕ) : Measure ℂ := Measure.uniformOfFinset (rootDirections k)

theorem direction_mem (hk : 0 < k) (z : ℂ) : z ∈ rootDirections k ↔ z^k = 1 :=
  mem_nthRootsFinset hk (1:ℂ)

theorem direction_card (hk : 0 < k) : (rootDirections k).card = k :=
  (Complex.isPrimitiveRoot_exp k hk.ne').card_nthRootsFinset

theorem direction_probability (hk : 0 < k) : IsProbabilityMeasure (directionLaw k) := by
  rw [isProbabilityMeasure_iff, directionLaw,Measure.uniformOfFinset_apply]
  simp only [mem_univ,Finset.filter_true,direction_card hk]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _)

theorem direction_support (_hk : 0 < k) :
    (directionLaw k).support = (rootDirections k : Set ℂ) := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed (rootDirections k).finite_toSet.isClosed
    rw [mem_ae_iff,directionLaw,Measure.uniformOfFinset_apply]
    simp
  · intro z hz
    rw [Measure.mem_support_iff_forall]
    intro s hs
    have h := singleton_subset_iff.mpr (mem_of_mem_nhds hs)
    apply lt_of_lt_of_le _ (measure_mono h)
    rw [directionLaw,Measure.uniformOfFinset_apply_singleton_of_mem hz]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

theorem direction_power_sum (hk : 0 < k) (m : ℕ) (hm : ¬ k ∣ m) :
    (∑ ζ ∈ rootDirections k, ζ^m) = 0 := by
  let b := Complex.exp (2*π*Complex.I/k)
  have hp : IsPrimitiveRoot b k := Complex.isPrimitiveRoot_exp _ hk.ne'
  have hb : b ≠ 0 := hp.ne_zero hk.ne'
  let s := ∑ ζ ∈ rootDirections k, ζ^m
  have h : b^m * s = s := by
    unfold s
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun ζ _ => b*ζ) ?_ ?_ ?_ ?_
    · intro ζ hζ
      rw [direction_mem hk,mul_pow,hp.pow_eq_one,(direction_mem hk _).mp hζ,one_mul]
    · intro z _ w _ e
      exact mul_left_cancel₀ hb e
    · intro z hz
      refine ⟨b⁻¹*z,?_,mul_inv_cancel_left₀ hb z⟩
      rw [direction_mem hk,mul_pow,inv_pow,hp.pow_eq_one,(direction_mem hk _).mp hz,
        inv_one,one_mul]
    · intro z _
      rw [mul_pow]
  have hn : b^m ≠ 1 := fun e => hm ((hp.pow_eq_one_iff_dvd m).mp e)
  exact (mul_eq_zero.mp (show (b^m-1)*s = 0 by rw [sub_mul,h,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr hn)

theorem direction_moment (hk : 0 < k) (m : ℕ) :
    (∫ z, z^m ∂directionLaw k) = if k ∣ m then (1:ℂ) else 0 := by
  by_cases hm : k ∣ m
  · have := direction_probability hk
    rw [ite_eq_left hm]
    have he : (fun z : ℂ => z^m) =ᵐ[directionLaw k] (fun _ => (1:ℂ)) := by
      filter_upwards [(directionLaw k).support_mem_ae] with z hz
      rw [direction_support hk] at hz
      obtain ⟨j,rfl⟩ := hm
      rw [pow_mul,(direction_mem hk _).mp hz,one_pow]
    rw [integral_congr_ae he]
    simp
  · rw [ite_eq_right hm,directionLaw,Measure.uniformOfFinset,
      integral_finsetSum_measure (fun i _ =>
        (integrable_dirac (f := fun z : ℂ => z^m) (by finiteness)).smul_measure (by rw [direction_card hk]; simp [hk.ne']))]
    simp only [integral_smul_measure,integral_dirac,Complex.real_smul]
    rw [← Finset.mul_sum, direction_power_sum hk m hm,mul_zero]

end HeunSpectralTrees.Periods

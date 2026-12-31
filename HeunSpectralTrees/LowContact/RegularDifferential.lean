module
public import HeunSpectralTrees.LowContact.MarkedNode
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Removing the factor 1/z by an exact differential -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology

namespace Broken

variable {k : ℕ} {u : Fin (k+1) → ℂ} {a : Arc} {b : ℂ} {S : Set ℝ}

/-- The regular test replacing the extra pole at the origin. -/
def test (k : ℕ) (P : ℂ → ℂ) (z : ℂ) :=
  dslope P 0 z + ((k:ℂ)-1)*deriv P z

theorem test_entire {P : ℂ → ℂ} (hp : Differentiable ℂ P) : Differentiable ℂ (test k P) := by
  have hs := (Complex.differentiableOn_dslope (c := (0:ℂ)) (s := Set.univ) Filter.univ_mem).mpr hp.differentiableOn
  exact (differentiableOn_univ.mp hs).add ((differentiable_const _).mul hp.deriv)

theorem poly_entire (u : Fin (k+1) → ℂ) : Differentiable ℂ (poly Finset.univ u) := by
  unfold poly
  fun_prop

def acted (P : ℂ → ℂ) (a : Arc) (t : ℝ) := a.y t*P (a.z t)

theorem Track.acted_power (hk : 2 ≤ k) (h : Track k (ratio u) b S a) {t : ℝ} (ht : t ∈ unit) :
    acted (poly Finset.univ u) a t ^ k = a.z t * poly Finset.univ u (a.z t) ^ (k-1) := by
  rw [acted,mul_pow,h.sheet _ ht,ratio]
  by_cases he : poly Finset.univ u (a.z t)=0
  · rw [he,zero_pow (by omega : k ≠ 0),zero_pow (by omega : k-1 ≠ 0),mul_zero,mul_zero]
  conv => lhs;rhs;rhs;rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [pow_succ]
  rw [mul_comm (_ ^ _),← mul_assoc,div_mul_cancel₀ _ he]

theorem Track.acted_cont (hk : 2 ≤ k) (h : Track k (ratio u) b S a) :
    ContinuousOn (acted (poly Finset.univ u) a) unit := by
  let P := poly Finset.univ u
  have hp : ContinuousOn (fun t => P (a.z t)) unit :=
    (poly_entire u).continuous.comp_continuousOn h.cont
  intro t ht
  by_cases he : a.y t = 0
  · have hz : acted P a t=0 := by rw [acted,he,zero_mul]
    have hc := (h.cont.mul (hp.pow (k-1)) t ht).tendsto
    have he' : (a.z * (fun t => P (a.z t)) ^ (k-1)) t=0 :=
      (h.acted_power hk ht).symm.trans (by rw [hz,zero_pow (by omega : k ≠ 0)])
    rw [he'] at hc
    change Tendsto (acted P a) (𝓝[unit] t) (𝓝 (acted P a t))
    rw [hz]
    exact power_zero (by omega : k ≠ 0) (hc.congr'
      (eventually_mem_nhdsWithin.mono fun _ hi => (h.acted_power hk hi).symm))
  have hi : t ∈ core := ⟨lt_of_le_of_ne ht.1 fun e => he (e ▸ h.left),
    lt_of_le_of_ne ht.2 fun e => he (e.symm ▸ h.right)⟩
  exact (h.lift t hi he).continuousWithinAt.mul (hp _ ht)

end Broken

end HeunSpectralTrees.LowContact.Motion

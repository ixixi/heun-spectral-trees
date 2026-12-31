module

public import HeunSpectralTrees.Main.RayDiskLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Cancellation at the moving end and error estimates at the fixed ends -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology

variable {k : ℕ} {Q : ℂ[X]} {t x : ℂ}
variable {Φ : ℕ → ℂ → ℂ} {R : ℕ → ℝ} {B : ℝ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ}

theorem shrink_weighted (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : ∀ i s, 0 < s → x ≠ Γ i s) (c : ι → ℂ)
    (h : ∀ᶠ n in atTop, DiskTest (Φ n) x (R n) B) (hr : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n => (∫ z, weightedField Γ c z * Φ n z) - weightedField Γ c x * ∫ z, Φ n z)
      atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    (shrink_ray (hγ i) hk hd hQ hm hq (ha i) h hr).const_mul (c i)
  simp only [mul_zero,Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h] with n hn
  rw [weighted_test hγ hk hd hQ hm hq c hn.compact hn.cont,weightedField,Finset.sum_mul]
  simp_rw [mul_assoc,mul_sub,Finset.sum_sub_distrib]

theorem shrink_cancelled (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (c : ι → ℂ)
    (ht : weightedField Γ c t = 0)
    (h : ∀ᶠ n in atTop, DiskTest (Φ n) t (R n) B) (hr : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, weightedField Γ c z * Φ n z) atTop (𝓝 0) := by
  simpa only [ht,zero_mul,sub_zero] using shrink_weighted hγ hk hd hQ hm hq
    (fun i s hs => ((hγ i).regular hk hd hm hs).1.symm) c h hr

theorem shrink_small (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : ∀ i s, 0 < s → x ≠ Γ i s) (c : ι → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, DiskTest (Φ n) x (R n) ε)
    (hr : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, weightedField Γ c z * Φ n z) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => ∫ z, Φ n z) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd' := diskBound_nonneg
    have hp : 0 < diskBound+1 := by positivity
    filter_upwards [h (ε/(diskBound+1)) (div_pos hε hp)] with n hn
    rw [dist_zero_right]
    refine ((norm_integral_le_integral_norm _).trans hn.mass).trans_lt ?_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    linarith
  have hv := (shrink_weighted hγ hk hd hQ hm hq ha c (h 1 one_pos) hr).add
    (hu.const_mul (weightedField Γ c x))
  simpa only [mul_zero,add_zero,sub_add_cancel] using hv

theorem spread_weighted (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (c : ι → ℂ)
    (h : ∀ᶠ n in atTop, DiskTest (Φ n) t (R n) B) (hr : Tendsto R atTop atTop) :
    Tendsto (fun n => ∫ z, weightedField Γ c z * Φ n z) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    (spread_ray (hγ i) hk hd hQ hm hq (fun s hs =>
      ((hγ i).regular hk hd hm hs).1.symm) h hr).const_mul (c i)
  simp only [mul_zero,Finset.sum_const_zero] at ht
  exact ht.congr' (h.mono fun n hn =>
    (weighted_test hγ hk hd hQ hm hq c hn.compact hn.cont).symm)

end HeunSpectralTrees.Energy

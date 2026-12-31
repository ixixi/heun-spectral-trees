module

public import HeunSpectralTrees.Main.RayApproximate
public import HeunSpectralTrees.Main.RayCombination
import Mathlib.Tactic.Ring

/-! # Tests concentrating at a point off all the open rays -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology

variable {k : ℕ} {Q : ℂ[X]} {t x : ℂ} {γ : ℝ → ℂ}
variable {Φ : ℕ → ℂ → ℂ} {R : ℕ → ℝ} {B : ℝ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ}

theorem shrink_ray (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : ∀ s : ℝ, 0 < s → x ≠ γ s)
    (h : ∀ᶠ n in atTop, DiskTest (Φ n) x (R n) B)
    (hr : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n => (∫ z, rayField γ z * Φ n z) - rayField γ x * ∫ z, Φ n z)
      atTop (𝓝 0) := by
  have hi := rayField_integrable hγ hk hd hQ hm hq ha
  have hj (n : ℕ) (hn : DiskTest (Φ n) x (R n) B) :=
    field_fubini hγ hk hd hQ hm hq hn.compact hn.cont
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun n s => oscillation (Φ n) x (γ s)) (f := fun _ => (0:ℂ))
    (fun s => B * diskBound * ‖1/(x-γ s)‖)
    (h.mono fun n hn => ((hj n hn).2.1.sub (hi.mul_const (∫ z, Φ n z))).aestronglyMeasurable)
    (h.mono fun n hn => (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      hn.oscillation_bound (ha s hs))
    (hi.norm.const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => shrinking_oscillation h hr (ha s hs))
  rw [integral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h] with n hn
  unfold oscillation
  rw [integral_sub (hj n hn).2.1 (hi.mul_const _),integral_mul_const,← (hj n hn).2.2]
  rfl

theorem spread_ray (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : ∀ s : ℝ, 0 < s → x ≠ γ s)
    (h : ∀ᶠ n in atTop, DiskTest (Φ n) x (R n) B)
    (hr : Tendsto R atTop atTop) :
    Tendsto (fun n => ∫ z, rayField γ z * Φ n z) atTop (𝓝 0) := by
  have hi := rayField_integrable hγ hk hd hQ hm hq ha
  have hj (n : ℕ) (hn : DiskTest (Φ n) x (R n) B) :=
    field_fubini hγ hk hd hQ hm hq hn.compact hn.cont
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun n s => poleMoment (Φ n) (γ s)) (f := fun _ => (0:ℂ))
    (fun s => 2*B*diskBound * ‖1/(x-γ s)‖)
    (h.mono fun n hn => (hj n hn).2.1.aestronglyMeasurable)
    (h.mono fun n hn => (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      hn.moment_bound (ha s hs))
    (hi.norm.const_mul _)
    (ae_of_all _ fun s => spreading_moment h hr (γ s))
  rw [integral_zero] at ht
  exact ht.congr' (h.mono fun n hn => (hj n hn).2.2.symm)

theorem weighted_test (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (c : ι → ℂ)
    {φ : ℂ → ℂ} (hc : HasCompactSupport φ) (hp : Continuous φ) :
    (∫ z, weightedField Γ c z * φ z) =
      ∑ i, c i * ∫ z, rayField (Γ i) z * φ z := by
  simp_rw [weightedField,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ fun i _ => (field_fubini (hγ i) hk hd hQ hm hq hc hp).1.const_mul (c i)]
  simp_rw [integral_const_mul]

end HeunSpectralTrees.Energy

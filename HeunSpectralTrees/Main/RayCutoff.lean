module

public import HeunSpectralTrees.Main.RayCombination
public import HeunSpectralTrees.Main.RayWeight
import Mathlib.Tactic.Ring

/-! # The energy identity with a compact cutoff -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ} {χ : ℂ → ℂ}

theorem cutoff_test (hk : 0 < k) (hξ : Q.roots = ↑(List.ofFn ξ))
    (F : ℂ → ℂ) (hp : ContDiff ℝ 1 χ)
    (hs : ∀ z ∈ tsupport χ, z ≠ t ∧ Q.eval z ≠ 0) :
    let M := multiplier k Q t (rationalPart ξ t F)
    ContDiff ℝ 1 (fun w => M w * χ w) ∧
    ∀ z, transposeTest k Q t (fun w => M w * χ w) z = M z * holTest χ z / 2 := by
  intro M
  have h (z : ℂ) (hz : z ∈ tsupport χ) :=
    multiplier_law hk (hs z hz).1 (hs z hz).2
      (rational_analytic hξ (hs z hz).1 (hs z hz).2 F)
  have he (z : ℂ) (hz : z ∉ tsupport χ) : χ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
    exact by_contra fun hx => hw (subset_tsupport _ hx)
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · exact (h z hz).1.mul hp.contDiffAt
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [he z hz] with w hw
    exact (congrArg (M w * ·) hw).trans (mul_zero _)
  intro z
  unfold transposeTest
  by_cases hz : z ∈ tsupport χ
  · have hh : holTest M z = -2 * connection k Q t z * M z := (h z hz).2
    rw [hol_mul ((h z hz).1.differentiableAt one_ne_zero) (hp.differentiable one_ne_zero z),
      hh]
    ring
  have hx : (fun w => M w * χ w) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [he z hz] with w hw
    exact (congrArg (M w * ·) hw).trans (mul_zero _)
  rw [hol_congr hx,hol_congr (he z hz)]
  simp [holTest,hx.eq_of_nhds]

theorem cutoff_energy (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (c : ι → ℂ)
    (hc : HasCompactSupport χ) (hp : ContDiff ℝ 1 χ)
    (hs : ∀ z ∈ tsupport χ, z ≠ t ∧ Q.eval z ≠ 0) :
    let F := weightedField Γ c
    let D := rationalPart ξ t F
    let M := multiplier k Q t D
    (∫ z, metricWeight k Q t z * (‖D z‖^2:ℝ) * χ z) +
      (∫ z, F z * (M z * holTest χ z / 2)) =
      (Real.pi:ℂ) * ∑ i, c i * ∫ s in Ioi (0:ℝ),
        conj (deriv (Γ i) s ^ 2 * D (Γ i s)) * χ (Γ i s) := by
  intro F D M
  have h := cutoff_test hk hξ F hp hs
  have hs' : tsupport (fun w => M w * χ w) ⊆ tsupport χ :=
    tsupport_mul_subset_right (f := M) (g := χ)
  have h₀ := weighted_distribution hγ hk hd hQ hm hq hξ c
    (φ := fun w => M w * χ w) hc.mul_left h.1 (fun z hz => hs z (hs' hz))
  have he (z : ℂ) : D z * (M z * χ z) =
      metricWeight k Q t z * (‖D z‖^2:ℝ) * χ z := by
    unfold M multiplier
    rw [← normSq_eq_norm_sq,←mul_conj]
    ring
  have e (i : ι) : (∫ s in Ioi (0:ℝ), source (Γ i) (fun w => M w * χ w) s) =
      ∫ s in Ioi (0:ℝ), conj (deriv (Γ i) s ^ 2 * D (Γ i s)) * χ (Γ i s) :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs =>
      source_multiplier (hγ i) hk hd hQ hm D χ hs)
  have hh : ∀ z, transposeTest k Q t (fun w => M w * χ w) z = M z * holTest χ z / 2 := h.2
  change (∫ z, D z * (M z * χ z)) + (∫ z, F z * transposeTest k Q t (fun w => M w * χ w) z)
    = (Real.pi:ℂ) * ∑ i, c i * ∫ s in Ioi (0:ℝ), source (Γ i) (fun w => M w * χ w) s at h₀
  simp only [he,hh,e] at h₀
  exact h₀

end HeunSpectralTrees.Energy

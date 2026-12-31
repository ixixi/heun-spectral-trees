module

public import HeunSpectralTrees.Main.RayExhaustion
public import HeunSpectralTrees.Main.RayCutoff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Strict positivity survives the removal of the cutoff -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Metric Complex
open scoped ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {ξ : Fin (k+1) → ℂ}
variable {D : ℂ → ℂ}

def massDensity (k : ℕ) (Q : ℂ[X]) (t : ℂ) (D : ℂ → ℂ) (z : ℂ) : ℂ :=
  metricWeight k Q t z * (‖D z‖ ^ 2 : ℝ)

theorem massDensity_eq (k : ℕ) (Q : ℂ[X]) (t : ℂ) (D : ℂ → ℂ) (z : ℂ) :
    massDensity k Q t D z = D z * multiplier k Q t D z := by
  unfold massDensity multiplier
  rw [← normSq_eq_norm_sq,←mul_conj]
  ring

theorem massDensity_nonneg (k : ℕ) (Q : ℂ[X]) (t : ℂ) (D : ℂ → ℂ) (z : ℂ) :
    0 ≤ (massDensity k Q t D z).re := by
  rw [massDensity,metricWeight,← ofReal_inv,← ofReal_pow,← ofReal_mul,ofReal_re]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem massDensity_pos (k : ℕ) (ht : z ≠ t) (hq : Q.eval z ≠ 0) (hD : D z ≠ 0) :
    0 < (massDensity k Q t D z).re := by
  rw [massDensity,metricWeight,← ofReal_inv,← ofReal_pow,← ofReal_mul,ofReal_re]
  have h : 0 < density k Q t z :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr ht) hq)) _
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr h)) (sq_pos_of_pos (norm_pos_iff.mpr hD))

theorem massDensity_integrable (hk : 0 < k) (hQ : Q.Monic)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (F : ℂ → ℂ) {n : ℕ}
    (hp : ContDiff ℝ 1 (exhaust ξ t n)) :
    Integrable (fun z => massDensity k Q t (rationalPart ξ t F) z * exhaust ξ t n z) volume := by
  have h := cutoff_test hk hξ F hp (fun _ hz => exhaust_regular hQ hξ n hz)
  simp only [massDensity_eq,mul_assoc]
  exact (pairing_integral ξ t F (exhaust_compact ξ t n).mul_left h.1.continuous).1

theorem positive_mass (hk : 0 < k) (hQ : Q.Monic)
    (hξ : Q.roots = ↑(List.ofFn ξ)) {F : ℂ → ℂ}
    (hu : energyCut F (multiplier k Q t (rationalPart ξ t F)) (exhaust ξ t))
    (ht : z ≠ t) (hq : Q.eval z ≠ 0) (hD : rationalPart ξ t F z ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      a ≤ (∫ w, massDensity k Q t (rationalPart ξ t F) w * exhaust ξ t n w).re := by
  let D := rationalPart ξ t F
  let G := massDensity k Q t D
  have hh : ContinuousAt G z := by
    have ha := rational_analytic hξ ht hq F
    have hx := ha.continuousAt.mul (multiplier_law hk ht hq ha).1.continuousAt
    refine hx.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact massDensity_eq k Q t D w
  have hp : 0 < (G z).re := massDensity_pos k ht hq hD
  let b := (G z).re / 2
  have hb : 0 < b := half_pos hp
  obtain ⟨u,hu',v,hv,h⟩ := eventually_prod_iff.mp (exhaust_plateau hξ ht hq)
  have he : ∀ᶠ w in 𝓝 z, b ≤ (G w).re :=
    (Complex.continuous_re.continuousAt.comp hh).eventually (le_mem_nhds (half_lt_self hp))
  obtain ⟨r,hr,h₀⟩ := Metric.eventually_nhds_iff_ball.mp (hv.and he)
  have hv' : 0 < volume.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' (measure_ball_lt_top.ne)
  refine ⟨volume.real (ball z r)*b,mul_pos hv' hb,?_⟩
  filter_upwards [hu'] with n hn
  have hi := massDensity_integrable hk hQ hξ F (hu.smooth n)
  have eqR : (∫ w, massDensity k Q t (rationalPart ξ t F) w * exhaust ξ t n w).re =
      ∫ w, (massDensity k Q t (rationalPart ξ t F) w * exhaust ξ t n w).re := (integral_re hi).symm
  rw [eqR]
  have hj : ∫ w, (ball z r).indicator (fun _ => b) w = volume.real (ball z r)*b := by
    rw [integral_indicator measurableSet_ball, setIntegral_const,smul_eq_mul]
  rw [← hj]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => hb.le) _)
    hi.re (ae_of_all _ fun w => ?_)
  dsimp only
  by_cases hw : w ∈ ball z r
  · have hex : exhaust ξ t n w = 1 := h hn (h₀ w hw).1
    rw [indicator_of_mem hw,hex,mul_one]
    exact (h₀ w hw).2
  obtain ⟨a,ha,he'⟩ := hu.range n w
  rw [indicator_of_notMem hw,he',mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (massDensity_nonneg _ _ _ _ _) ha.1

end HeunSpectralTrees.Energy

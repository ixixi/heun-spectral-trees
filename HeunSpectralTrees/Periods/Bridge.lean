module

public import HeunSpectralTrees.Periods.PeriodChain
public import HeunSpectralTrees.Periods.ShiftedSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Joining any two nonzero points in a punctured chart -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t a b : ℂ} {γ : ℝ → ℂ} {r R x : ℝ}

/-- Only two fixed logarithms occur. The path is permitted to wind. -/
def bridge (a b : ℂ) (x : ℝ) := exp ((1-(x:ℂ))*log a + (x:ℂ)*log b)

theorem bridge_smooth (a b : ℂ) : ContDiff ℝ 1 (bridge a b) := by
  unfold bridge
  have h : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := ofRealCLM.contDiff
  fun_prop

theorem bridge_ne (a b : ℂ) (x : ℝ) : bridge a b x ≠ 0 := exp_ne_zero _

theorem bridge_start (ha : a ≠ 0) (b : ℂ) : bridge a b 0 = a := by
  simp [bridge,exp_log ha]

theorem bridge_end (hb : b ≠ 0) (a : ℂ) : bridge a b 1 = b := by
  simp [bridge,exp_log hb]

theorem bridge_norm_le (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖bridge a b x‖ ≤ max ‖a‖ ‖b‖ := by
  have h (z : ℂ) (hz : z ≠ 0) : Real.exp (log z).re = ‖z‖ := by
    rw [← norm_exp,exp_log hz]
  have he : ‖bridge a b x‖ = Real.exp ((1-x)*(log a).re + x*(log b).re) := by
    rw [bridge,norm_exp]
    simp
  rw [he,← h _ ha,← h _ hb]
  rcases le_total (log a).re (log b).re with hl|hl
  · apply le_max_of_le_right
    exact Real.exp_le_exp.mpr (by nlinarith [hx.1,hx.2])
  · apply le_max_of_le_left
    exact Real.exp_le_exp.mpr (by nlinarith [hx.1,hx.2])

theorem ordinary_ray (hγ : IsShortestRay k Q t γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hr : 0 < r) (hR : r ≤ R) : OrdinaryArc k Q t (rayArc γ r R) (rayLift γ r R) := by
  obtain ⟨_,_,hdz,hn,hc⟩ := rayArc_data hγ hk hd hQ hm hr hR
  refine ⟨fun x hx => ⟨hn x hx,hc x hx⟩,
    fun x hx => (rayArc_derivative hγ hk hd hm hr hR hx).differentiableAt,hdz,?_⟩
  intro x hx
  have ht : Continuous (rayTime r R) := by unfold rayTime; fun_prop
  exact ((hγ.acceleration hk hd hm (rayTime_pos hr hR hx)).continuousAt.comp
    ht.continuousAt).inv₀ (hγ.velocity_ne_zero hk hd hQ hm (rayTime_pos hr hR hx))

end HeunSpectralTrees.Periods

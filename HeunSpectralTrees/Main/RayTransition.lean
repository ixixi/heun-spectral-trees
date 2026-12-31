module

public import HeunSpectralTrees.Main.RayDiskWeighted
public import HeunSpectralTrees.Main.RayBump
public import HeunSpectralTrees.Main.RayFar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Test functions supported on a transition annulus -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Set Filter Topology Metric Bornology

variable {M A : ℂ → ℂ} {x : ℂ} {r B C : ℝ}

def transition (M : ℂ → ℂ) (x : ℂ) (r : ℝ) (A : ℂ → ℂ) (z : ℂ) :=
  M z * holTest (radial x r) z * A z

theorem transition_support (M A : ℂ → ℂ) (x : ℂ) (hr : 0 < r) :
    tsupport (transition M x r A) ⊆ {z | ‖z-x‖ ∈ Icc (r/2) r} := by
  apply closure_minimal
  · intro z hz
    exact radial_derivative_range hr (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
  exact isClosed_Icc.preimage (show Continuous (fun z : ℂ => ‖z-x‖) by fun_prop)

theorem transition_disk (hr : 0 < r) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : ∀ z : ℂ, ‖holTest (radial x r) z‖ ≤ C/r)
    (hm : ∀ z : ℂ, ‖z-x‖ ∈ Icc (r/2) r → ContinuousAt M z ∧ ‖z-x‖ * ‖M z‖ ≤ B)
    (ha : Continuous A) (hu : ∀ z, ‖A z‖ ≤ 1) :
    DiskTest (transition M x r A) x r (2*B*C) := by
  have ht := transition_support M A x hr
  refine ⟨hr,by positivity,?_,?_,?_⟩
  · refine continuous_of_tsupport fun z hz => ?_
    exact ((hm z (ht hz)).1.mul (holTest_regular (radial_compact x hr)
      (radial_smooth x r)).2.continuousAt).mul ha.continuousAt
  · intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (ht (subset_tsupport _ hz)).2
  intro z
  by_cases h : transition M x r A z = 0
  · rw [h,norm_zero]
    positivity
  have h₁ := ht (subset_tsupport _ h)
  have hv := hm z h₁
  have h₂ : ‖M z‖ ≤ 2*B/r := by
    rw [le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right h₁.1 (norm_nonneg (M z))]
  rw [transition,norm_mul,norm_mul]
  calc
    _ ≤ ‖M z‖ * ‖holTest (radial x r) z‖ := mul_le_of_le_one_right (by positivity) (hu z)
    _ ≤ 2*B/r * (C/r) := mul_le_mul h₂ (hd z) (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_mul_div_comm, sq]

variable {R : ℕ → ℝ} {P : ℂ → Prop}

theorem small_annuli (hr : Tendsto R atTop (𝓝 0)) (h : ∀ᶠ z in 𝓝[≠] x, P z) :
    ∀ᶠ n in atTop, 0 < R n → ∀ z, ‖z-x‖ ∈ Icc (R n / 2) (R n) → P z := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
  intro h₀ z hz
  have hx := (half_pos h₀).trans_le hz.1
  exact hp z (mem_ball_iff_norm.mpr (hz.2.trans_lt hn)) (sub_ne_zero.mp (norm_pos_iff.mp hx))

theorem large_annuli (x : ℂ) (hr : Tendsto R atTop atTop) (h : ∀ᶠ z in cobounded ℂ, P z) :
    ∀ᶠ n in atTop, ∀ z, ‖z-x‖ ∈ Icc (R n / 2) (R n) → P z := by
  obtain ⟨δ,_,hδ⟩ := (Metric.hasBasis_cobounded_compl_ball x).eventually_iff.mp h
  filter_upwards [hr.eventually (eventually_ge_atTop (2*δ))] with n hn
  intro z hz
  apply hδ
  rw [mem_compl_iff,mem_ball,not_lt,dist_eq_norm]
  linarith [hz.1]

end HeunSpectralTrees.Energy

module

public import HeunSpectralTrees.Main.Exclusion
public import HeunSpectralTrees.Geometry.DirectionEquality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transport of the normalized branch along a distant minimizing ray -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Filter Topology Bornology Geometry Set
variable {k : ℕ} (A : Operator k) {t : ℂ} {γ : ℝ → ℂ}

theorem normalized_at_end (ht : t ≠ 0) (ha : AnalyticAt ℂ (A.outgoing t) 0) :
    ∀ᶠ z in cobounded ℂ, A.outgoing t (t/z) = endFactor k (A.Q k) t z⁻¹ := by
  have hd : HasStrictDerivAt (fun x : ℂ => x^k) (k:ℂ) 1 := by
    simpa only [one_pow,mul_one] using hasStrictDerivAt_pow k (1:ℂ)
  have hi := hd.eventually_left_inverse (Nat.cast_ne_zero.mpr A.pos.ne')
  have h₁ := ha.continuousAt.tendsto
  rw [outgoing_zero] at h₁
  have h₂ := (endFactor_differentiable k A.monic t).continuousAt.tendsto
  rw [endFactor_zero k A.monic] at h₂
  have h₃ : Tendsto (fun z : ℂ => t/z) (cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=t)).mul
      (tendsto_inv₀_cobounded (α:=ℂ))
  filter_upwards [h₃.eventually (h₁.eventually hi),
    tendsto_inv₀_cobounded.eventually (h₂.eventually hi),eventually_ne_cobounded 0]
    with z hz he hn
  rw [← hz,← he,A.outgoing_at_inv ht hn,← endFactor_inv A.degree_top t hn,
    one_div,Complex.cpow_nat_inv_pow _ A.pos.ne']

def outgoingPhase (t : ℂ) (γ : ℝ → ℂ) (s : ℝ) :=
  A.outgoing t (t/γ s) / γ s * deriv γ s

theorem phase_power (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) (ht : t ≠ 0) {s : ℝ} (hs : 0 < s) (hz : γ s ≠ 0) :
    A.outgoingPhase t γ s ^ k = 1 := by
  rw [outgoingPhase,mul_pow,div_pow,A.outgoing_at_inv ht hz,mul_div_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]
  exact hγ.phase_eq_one A.pos A.degree_top A.monic hm hs

theorem phase_one_at (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hr : ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ → ∀ s, ‖t‖ ≤ ‖γ s‖)
    (ha : ∀ w ∈ Metric.ball (-1:ℂ) 2, AnalyticAt ℂ (A.outgoing t) w) (ht : t ≠ 0) :
    ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ →
      ∀ s : ℝ, 0 < s → A.outgoingPhase t γ s = 1 := by
  intro γ hγ s hs
  have hn (u : ℝ) : γ u ≠ 0 := norm_pos_iff.mp
    ((norm_pos_iff.mpr ht).trans_le (hr γ hγ u))
  have h (u : ℝ) (hu : 0 < u) : HasDerivAt (A.outgoingPhase t γ) 0 u := by
    have hw : t/γ u ∈ Metric.ball (-1:ℂ) 2 := in_outer_ball
      (by rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn u)),one_mul]; exact hr γ hγ u)
      (fun h => (hγ.regular A.pos A.degree_top hm hu).1
        ((div_eq_one_iff_eq (hn u)).mp h).symm)
    have hv := (hγ.acceleration A.pos A.degree_top hm hu).continuousAt
    have hg := hγ.2.1.continuousAt (x:=u)
    have hf : ContinuousAt (A.outgoingPhase t γ) u :=
      (((ha _ hw).continuousAt.comp' (f:=fun y => t/γ y) (x:=u)
        (continuousAt_const.div hg (hn u))).div hg (hn u)).mul hv
    have hp := A.phase_power hm hγ ht hu (hn u)
    have hn' : A.outgoingPhase t γ u ≠ 0 :=
      fun e => by rw [e,zero_pow A.pos.ne'] at hp; exact zero_ne_one hp
    have hi := (hasStrictDerivAt_pow k (A.outgoingPhase t γ u)).eventually_left_inverse
      (mul_ne_zero (Nat.cast_ne_zero.mpr A.pos.ne') (pow_ne_zero _ hn'))
    apply (hasDerivAt_const u (A.outgoingPhase t γ u)).congr_of_eventuallyEq
    filter_upwards [hf.eventually hi,lt_mem_nhds hu] with x hx hx'
    rw [← hx,A.phase_power hm hγ ht hx' (hn x),← hp]
    exact hi.self_of_nhds
  have h₀ := A.normalized_at_end ht (ha _ (in_outer_ball (by norm_num) zero_ne_one))
  have he : Tendsto γ atTop (cobounded ℂ) := tendsto_norm_atTop_iff_cobounded.mp
    (hγ.escape A.pos A.degree_top A.monic hm)
  obtain ⟨u,hu,hu',hvel⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((he.eventually h₀).and (hγ.end_velocity A.pos A.degree_top A.monic hm))).exists
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (show DifferentiableOn ℝ (A.outgoingPhase t γ) (Ioi 0) from fun x hx =>
      (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hs hu
  rw [hconst,outgoingPhase,hu']
  exact hvel.2

theorem phase_one (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∀ᶠ t in cobounded ℂ, ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ →
      ∀ s : ℝ, 0 < s → A.outgoingPhase t γ s = 1 := by
  filter_upwards [A.exterior_radius hm,A.outgoing_analytic,eventually_ne_cobounded 0]
    with t hr ha ht
  exact A.phase_one_at hm hr ha ht

end HeunSpectralTrees.Operator

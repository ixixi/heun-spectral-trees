module

public import HeunSpectralTrees.Main.RayFar
public import HeunSpectralTrees.Main.RayCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Absolute convergence of the line integrals on the rays -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Bornology Complex

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ξ : Fin (k+1) → ℂ}
variable {γ : ℝ → ℂ} {M F : ℂ → ℂ}

theorem bounded_on_ray (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hm' : ∀ z, z ≠ t → Q.eval z ≠ 0 → ContinuousAt M z)
    (h₁ : ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝[≠] t, ‖z-t‖ * ‖M z‖ ≤ B)
    (h₂ : ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in cobounded ℂ, ‖z-t‖ * ‖M z‖ ≤ B) :
    ∃ B : ℝ, 0 < B ∧ ∀ s, 0 < s → ‖γ s-t‖ * ‖M (γ s)‖ ≤ B := by
  obtain ⟨A,hA,ha⟩ := h₁
  obtain ⟨B,_,hb⟩ := h₂
  have ht : Tendsto γ (𝓝[>] 0) (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ.tendsto_start, by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hγ.regular hk hd hm hs).1⟩
  obtain ⟨a,ha',ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually ha)
  have hu := tendsto_norm_atTop_iff_cobounded.mp (hγ.escape hk hd hQ hm)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hu.eventually hb)
  have hg := hγ.2.1
  have hc : ContinuousOn (fun s => ‖γ s-t‖ * ‖M (γ s)‖) (Icc a b) := by
    intro s hs
    have h := hγ.regular hk hd hm (ha'.trans_le hs.1)
    exact (((hg.continuousAt.sub continuousAt_const).norm).mul
      ((hm' _ h.1 h.2).comp hg.continuousAt).norm).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max A (max B C),hA.trans_le (le_max_left ..),fun s hs => ?_⟩
  rcases lt_or_ge s a with h | h
  · exact (show ‖γ s-t‖ * ‖M (γ s)‖ ≤ A from ha ⟨hs,h⟩).trans (le_max_left ..)
  refine le_max_of_le_right ?_
  rcases le_or_gt b s with h'|h'
  · exact (hb s h').trans (le_max_left ..)
  exact le_max_of_le_right ((le_abs_self _).trans (hC s ⟨h,h'.le⟩))

theorem tangent_integrable (hγ : IsShortestRay k Q t γ)
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ))
    (ht : F t = 0) (hs : (∑ j, F (ξ j)) = 0) (hl : (∑ j, ξ j * F (ξ j)) = 0) :
    IntegrableOn (fun s => deriv γ s ^ 2 * rationalPart ξ t F (γ s)) (Ioi (0:ℝ)) := by
  have hk' : 0 < k := by omega
  let D := rationalPart ξ t F
  let M := multiplier k Q t D
  have hM : ∀ z, z ≠ t → Q.eval z ≠ 0 → ContinuousAt M z :=
    fun _ hu hv => (multiplier_law hk' hu hv (rational_analytic hξ hu hv F)).1.continuousAt
  obtain ⟨B,hB,hb⟩ := bounded_on_ray hγ hk' hd hQ hm hM
    (multiplier_tip hk hξ hq ht) (multiplier_far hk hξ hQ ht hs hl)
  have hi := rayField_integrable hγ hk' hd hQ hm hq
    (fun s hs => (hγ.regular hk' hd hm hs).1.symm)
  have hc : ContinuousOn (fun s => D (γ s)) (Ioi 0) := by
    intro s hs
    have h := hγ.regular hk' hd hm hs
    exact ((rational_analytic hξ h.1 h.2 F).continuousAt.comp hγ.2.1.continuousAt).continuousWithinAt
  refine Integrable.mono' (hi.norm.const_mul B)
    (((measurable_deriv γ).pow_const 2).aestronglyMeasurable.mul
      (hc.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
  have hn := sub_ne_zero.mpr (hγ.regular hk' hd hm h).1
  have hv : (deriv γ s)^k = Q.eval (γ s)/(γ s-t) := by
    rw [←hγ.arclength hk' hd hQ hm h,mul_div_cancel_left₀ _ hn]
  have hh : ‖deriv γ s ^ 2 * D (γ s)‖ = ‖M (γ s)‖ := by
    unfold M multiplier
    rw [metricWeight_of_frame hk' hv,norm_mul,norm_mul,norm_mul,norm_conj,norm_conj,norm_pow,sq]
  change ‖deriv γ s ^ 2 * D (γ s)‖ ≤ B * ‖1/(t-γ s)‖
  rw [hh,norm_div,norm_one,norm_sub_rev t,← mul_div_assoc,mul_one,le_div_iff₀ (norm_pos_iff.mpr hn),mul_comm]
  exact hb _ h

end HeunSpectralTrees.Energy

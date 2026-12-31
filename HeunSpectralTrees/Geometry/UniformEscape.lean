module

public import HeunSpectralTrees.Geometry.EndPatch
public import HeunSpectralTrees.Geometry.Sample
public import HeunSpectralTrees.Geometry.TerminalDirection
import Mathlib.Tactic.Linarith

/-! # A uniform threshold for the cylindrical part of a minimizing ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {r R ρ : ℝ}
    {P G : ℂ → ℂ}

theorem uniform_escape (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hr : 0 < r) :
    ∃ R > (0:ℝ), ∀ᶠ q in 𝓝 p, ∀ γ, RayAt q γ →
      ∀ s > R, γ s ≠ 0 ∧ (γ s)⁻¹ ∈ ball (0:ℂ) r := by
  let D := fun z : ℂ => distanceTo k (rootPolynomial p.1) p.2 p.2 {z}
  have hc : Continuous D := (continuous_distanceTo hk (natDegree_rootPolynomial p.1)
    hm p.2).comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) r⁻¹).exists_isMaxOn
    ⟨0,mem_closedBall_self (inv_pos.mpr hr).le⟩ hc.continuousOn
  refine ⟨D z + 1,add_pos_of_nonneg_of_pos (distanceTo_nonneg _ _ _ _ _) zero_lt_one,?_⟩
  filter_upwards [moving_tip_cost hk hm (continuous_fst.tendsto p) (continuous_snd.tendsto p)
    zero_lt_one] with q h γ hγ s hs
  have h₀ := distanceTo_nonneg k (rootPolynomial p.1) p.2 p.2 {z}
  change 0 ≤ D z at h₀
  have he := hγ.time (show 0 ≤ s by linarith)
  have hh : r⁻¹ < ‖γ s‖ := by
    by_contra! hle
    have hx : D (γ s) ≤ D z := hz (show γ s ∈ closedBall (0:ℂ) r⁻¹ by simpa using hle)
    have hd : |s - D (γ s)| ≤ 1 := by
      have hd' := h (γ s)
      rw [he] at hd'
      exact hd'
    linarith [(abs_le.mp hd).2]
  exact ⟨norm_pos_iff.mp ((inv_pos.mpr hr).trans hh),by
    rw [mem_ball,dist_zero_right,norm_inv]
    exact inv_lt_of_inv_lt₀ hr hh⟩

theorem EndPatch.factor_continuous (h : EndPatch k Q t P G r ρ) (hQ : Q.Monic) :
    ContinuousOn (endFactor k Q t) (ball (0:ℂ) r) := by
  have hh : ContinuousOn (fun z : ℂ => 1 + z * deriv P z) (ball (0:ℂ) r) :=
    continuousOn_const.add (continuousOn_id.mul (fun w hw =>
      (h.2.2.1 _ hw).1.deriv.continuousAt.continuousWithinAt))
  refine hh.congr ?_
  intro w hw
  change endFactor k Q t w = 1 + w * deriv P w
  rw [(h.2.2.1 _ hw).2.1.deriv]
  by_cases hw' : w = 0
  · simp [hw',endFactor_zero k hQ]
  rw [dslope_of_ne _ hw',slope_def_field,endFactor_zero k hQ,sub_zero,
    mul_div_cancel₀ _ hw',add_sub_cancel]

theorem EndPatch.ray_velocity (h : EndPatch k Q t P G r ρ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hγ : IsShortestRay k Q t γ) (hR : 0 < R)
    (hout : ∀ s > R, γ s ≠ 0 ∧ (γ s)⁻¹ ∈ ball (0:ℂ) r) :
    ∀ s > R, endDifferential k Q t (γ s) * deriv γ s = 1 := by
  let v := fun s => endDifferential k Q t (γ s) * deriv γ s
  have hc : ContinuousOn v (Ioi R) := by
    have he : ContinuousOn (fun s => endFactor k Q t (γ s)⁻¹) (Ioi R) :=
      (h.factor_continuous hQ).comp
        (hγ.2.1.continuousOn.inv₀ (fun s hs => (hout s hs).1)) (fun s hs => (hout s hs).2)
    exact (he.div hγ.2.1.continuousOn (fun s hs => (hout s hs).1)).mul
      (fun s hs => (hγ.acceleration hk hd hm (hR.trans hs)).continuousAt.continuousWithinAt)
  have hf : (v '' Ioi R).Finite := by
    apply (nthRootsFinset k (1:ℂ)).finite_toSet.subset
    rintro _ ⟨s,hs,rfl⟩
    apply (mem_nthRootsFinset hk _).mpr
    rw [show v s = endDifferential k Q t (γ s) * deriv γ s from rfl,mul_pow,
      endDifferential_pow hk hd t (hout s hs).1]
    exact hγ.phase_eq_one hk hd hQ hm (hR.trans hs)
  have hs : (v '' Ioi R).Subsingleton := Set.not_nontrivial_iff.mp fun hn =>
    (isPreconnected_Ioi.image v hc).infinite_of_nontrivial hn hf
  obtain ⟨u,hu,_,he⟩ := ((eventually_gt_atTop R).and (hγ.end_velocity hk hd hQ hm)).exists
  exact fun s h₁ => (hs (mem_image_of_mem v h₁) (mem_image_of_mem v hu)).trans he

end HeunSpectralTrees.Geometry

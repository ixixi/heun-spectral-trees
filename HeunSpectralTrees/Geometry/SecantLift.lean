module

public import HeunSpectralTrees.Geometry.RadialAngles
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue

/-! # A continuous angle of the divided difference of one simple ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ}

/-- Continuity across the diagonal uses the strict derivative. -/
theorem joint_dslope {s : ℝ} (hd : ∀ᶠ r in 𝓝 s, HasDerivAt γ (deriv γ r) r)
    (hc : ContinuousAt (deriv γ) s) :
    ContinuousAt (fun p : ℝ × ℝ => dslope γ p.2 p.1) (s,s) := by
  have h := hasDerivAtFilter_iff_tendsto.mp
    (hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd hc)
  change Tendsto _ _ (𝓝 (dslope γ s s))
  rw [dslope_same]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε),
    Metric.tendsto_nhds.mp (hc.tendsto.comp
      (continuousAt_fst (p := (s,s))).tendsto) ε hε] with p h₁ h₂
  by_cases he : p.1 = p.2
  · rw [← he,dslope_same]
    exact h₂
  · rw [dist_eq_norm,dslope_of_ne _ he,slope_def_module]
    change ‖p.1-p.2‖⁻¹*‖γ p.1-γ p.2-(p.1-p.2) • deriv γ s‖ < ε at h₁
    rwa [← norm_inv,← norm_smul,smul_sub,inv_smul_smul₀ (sub_ne_zero.mpr he)] at h₁

theorem IsShortestRay.secant_lift (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∃ B : ℝ × ℝ → ℝ, ContinuousOn B {p | 0 < p.1} ∧
      ∀ s > 0, ∀ r, unitDirection (dslope γ r s) = phase (B (s,r)) := by
  let U := {p : ℝ × ℝ | 0 < p.1}
  let f := fun p : ℝ × ℝ => dslope γ p.2 p.1
  have hf : ContinuousOn f U := by
    rintro ⟨s,r⟩ (hs : 0 < s)
    apply ContinuousAt.continuousWithinAt
    rcases eq_or_ne s r with he|he
    · subst r
      refine joint_dslope ?_ (hγ.acceleration hk hd hm hs).continuousAt
      filter_upwards [lt_mem_nhds hs] with x hx
      exact (hγ.differentiableAt hk hd hm hx).hasDerivAt
    · have ht : ContinuousAt (fun p : ℝ × ℝ => (p.1-p.2)⁻¹ • (γ p.1-γ p.2)) (s,r) :=
        ((continuousAt_fst.sub continuousAt_snd).inv₀ (sub_ne_zero.mpr he)).smul
          (((hγ.2.1.comp continuous_fst).sub (hγ.2.1.comp continuous_snd)).continuousAt)
      refine ht.congr ?_
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
        (show (s,r) ∈ {p : ℝ × ℝ | p.1 ≠ p.2} from he)] with p hp
      exact (dslope_of_ne γ hp).symm
  have hn : ∀ p ∈ U, f p ≠ 0 := by
    rintro ⟨s,r⟩ (hs : 0 < s)
    change dslope γ r s ≠ 0
    rcases eq_or_ne s r with he|he
    · rw [← he,dslope_same]
      exact hγ.velocity_ne_zero hk hd hQ hm hs
    intro hz
    have h : γ s = γ r := sub_eq_zero.mp (by rw [← sub_smul_dslope γ r s,hz,smul_zero])
    rcases le_total 0 r with hr|hr
    · exact he (hγ.injOn hs.le hr h)
    · exact (hγ.regular hk hd hm hs).1 (h.trans (hγ.1 r hr))
  have hu : Convex ℝ U := by
    intro x hx y hy a b ha hb h
    exact (convex_Ioi (0:ℝ)) (show 0 < x.1 from hx) (show 0 < y.1 from hy) ha hb h
  obtain ⟨B,hb,he⟩ := phase_lift hu (isOpen_lt continuous_const continuous_fst)
    ⟨(1,0),show (0:ℝ) < 1 from zero_lt_one⟩ hf hn
  exact ⟨B,hb,fun s hs r => he (s,r) hs⟩

end HeunSpectralTrees.Geometry

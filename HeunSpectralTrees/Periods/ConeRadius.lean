module

public import HeunSpectralTrees.Periods.ConeTipIntegral
public import HeunSpectralTrees.Periods.ConeMiddle

/-! # Uniform choice of small initial subarcs and all nearby marked points -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {ρ : ℝ}
    {U : ℂ × ℂ → ℂ}

theorem coneRadius (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (hρ : 0 < ρ)
    (hu : ∀ᶠ a in 𝓝 (p.2,p.2), AnalyticAt ℂ U a ∧ coneIdentity k (rootPolynomial p.1) U a)
    (h₀ : U (p.2,p.2) = 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ G F : ℂ → ℂ,
      (∀ z ∈ closedBall p.2 ρ, AnalyticAt ℂ F z ∧ (rootPolynomial p.1).eval z * F z ^ k = 1) →
      (∀ᶠ s in 𝓝 p.2, G s ^ k = γ r-s) →
      (∀ᶠ s in 𝓝 p.2, tipY k (γ r) G F s 1 = liftSpeed k p.2 γ s r) →
      ∀ᶠ s in 𝓝 p.2, tipAction k (γ r) G F s = coneRay k U p.2 γ s r := by
  have hd := cone_nondegenerate hk ht hu.self_of_nhds.1 (hu.mono fun _ h => h.2) h₀
  obtain ⟨d,hd',ha⟩ := Metric.eventually_nhds_iff.mp (hu.and
    ((dz_analytic hu.self_of_nhds.1).continuousAt.eventually_ne hd))
  have hg : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 p.2) := by
    rw [← hγ.1 0 le_rfl]
    exact hγ.2.1.continuousAt.continuousWithinAt
  have hh := lt_min hd' hρ
  filter_upwards [hg.eventually (ball_mem_nhds p.2 hh),self_mem_nhdsWithin] with r hr hr'
  intro G F hF hG he
  have hn := (hγ.regular hk (natDegree_rootPolynomial p.1) hm hr').1
  filter_upwards [hG,he,ball_mem_nhds p.2 hh,continuousAt_id.eventually_ne hn.symm]
    with s hs hs' hs₁ hs₂
  have hx (x) (h : x ∈ Icc (0:ℝ) 1) : tipZ k (γ r) s x ∈ ball p.2 (min d ρ) :=
    (convex_ball p.2 _).segment_subset hs₁ hr (tip_segment k (γ r) s h)
  have h₁ (x) (h : x ∈ Icc (0:ℝ) 1) := @ha (s,tipZ k (γ r) s x)
    (by rw [Prod.dist_eq]; exact max_lt (lt_min_iff.mp hs₁).1 (lt_min_iff.mp (hx _ h)).1)
  change s ≠ γ r at hs₂
  rw [cone_tip_integral (Q := rootPolynomial p.1) (U := U) hk hs₂.symm hs
    (fun x h => ⟨(h₁ x h).1.1,(h₁ x h).1.2,(h₁ x h).2⟩)
    (fun x h => hF _ (le_of_lt (lt_min_iff.mp (mem_ball.mp (hx x h))).2)),hs']
  rfl

end HeunSpectralTrees.Periods

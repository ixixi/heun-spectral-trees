module

public import HeunSpectralTrees.Main.FluxImage
import Mathlib.Tactic.Ring

/-! # The loss of angular gap equals mass on short closed subarcs -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial MeasureTheory Metric
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {z : ℝ → ℂ} {u : ℝ}
    {γ δ : ℝ → ℝ → ℂ} {μ : ProbabilityMeasure ℂ} {c : ℝ}

theorem flux_local (hz : AnalyticAt ℝ z u)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hp : ∀ᶠ x in 𝓝 u, OrientedPair k Q (z x) (deriv z x) (γ x) (δ x))
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 (z u)] fun w ↦ metricHeight k Q w - c) :
    ∃ U ∈ 𝓝 u, ∀ a b, a ≤ b → Icc a b ⊆ U →
      (μ : Measure ℂ).real (z '' Icc a b) = rayGap (γ a) (δ a) - rayGap (γ b) (δ b) := by
  obtain ⟨A,B,hB,hf⟩ := oriented_coordinate hz hk hd hQ hm hp
  let f := arcParameter A B (z u) z
  obtain ⟨w,r,d,hr,hδ,h₀,hw,hi,_,hme⟩ := selected_measure hs he hB
  have ht := recover_on_curve hB hz hr h₀ hw hi (hf.mono (fun _ h ↦ h.2.2.1))
  have h₁ : Tendsto f (𝓝 u) (𝓝 0) := by
    rw [← show f u = 0 by simp [f,arcParameter,actionChart]]
    exact hf.self_of_nhds.1
  have h₂ : ∀ᶠ x in 𝓝 u, ContinuousAt z x ∧ z x ∈ ball (z u) d ∧
      f x ∈ Ioo (-r) r ∧ edgeCurve w (f x) = z x := by
    filter_upwards [hz.eventually_analyticAt,hz.continuousAt.eventually
      (ball_mem_nhds (z u) hδ),h₁.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr),ht]
        with x ha hb hc hx
    exact ⟨ha.continuousAt,hb,hc,hx⟩
  obtain ⟨U,hU,hv⟩ := eventually_iff_exists_mem.mp (hf.and h₂)
  refine ⟨U,hU,?_⟩
  intro a b hab hab'
  have hc : ContinuousOn f (Icc a b) := fun x hx ↦
    (hv x (hab' hx)).1.1.continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    (fun x hx ↦ (hv x (hab' (interior_subset hx))).1.2.1)
  have hg : ContinuousOn (edgeCurve w) (Ioo (-r) r) :=
    hw.continuousOn.comp (f := fun x : ℝ ↦ (x:ℂ)*I) (by fun_prop) (fun _ h ↦ imaginary_mem_ball h)
  rw [restricted_push_mass measurableSet_Ioo hg (edgeCurve_injective hi) hme
    (show ContinuousOn z (Icc a b) from fun x hx ↦ (hv x (hab' hx)).2.1.continuousWithinAt)
    (fun x hx ↦ (hv _ (hab' hx)).2.2.1)
    (fun x hx ↦ (hv _ (hab' hx)).2.2.2.1)
    (fun x hx ↦ (hv _ (hab' hx)).2.2.2.2)
    hab hc hmono.monotoneOn,
    (hv a (hab' (left_mem_Icc.mpr hab))).1.2.2.2,(hv b (hab' (right_mem_Icc.mpr hab))).1.2.2.2]
  unfold f
  ring

end HeunSpectralTrees.Planar

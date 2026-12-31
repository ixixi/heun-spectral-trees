module

public import HeunSpectralTrees.Main.FluxPrefix
import Mathlib.Tactic.Linarith

/-! # The gap on an entire half-arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Selection Polynomial Set Filter MeasureTheory Metric
open scoped Topology
variable {k : ℕ} {Q : ℂ[X]} {z : ℝ → ℂ} {r : ℝ} {μ : ProbabilityMeasure ℂ}
    [NullSingletonClass (μ : Measure ℂ)] {c : ℝ}

theorem constant_on_arc {P : ℝ → ℝ} (hr : 0 < r)
    (h : ∀ u ∈ Ioo (0:ℝ) r, ∃ U ∈ 𝓝 u, ∀ a b, a ≤ b → Icc a b ⊆ U → P a = P b) :
    ∃ v, ∀ x ∈ Ioo (0:ℝ) r, P x = v := by
  have h' : ∀ x ∈ Ioo (0:ℝ) r, HasDerivAt P 0 x := by
    intro x hx
    obtain ⟨U,hU,hh⟩ := h x hx
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
    have h₀ := mem_ball_self (x := x) hε
    apply (hasDerivAt_const x (P x)).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds x hε] with y hy
    rcases le_total y x with h₁|h₁
    · exact hh _ _ h₁ (Subset.trans ((convex_ball x ε).ordConnected.out hy h₀) hsub)
    · exact (hh _ _ h₁ (Subset.trans ((convex_ball x ε).ordConnected.out h₀ hy) hsub)).symm
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hr
  exact ⟨P x,fun y hy ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ P (Ioo 0 r) from fun x hx ↦
      (h' x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (h' x hx).deriv) hy hx⟩

theorem flux_extended (hr : 0 < r) (hc : ContinuousOn z (Ico 0 r)) (hi : InjOn z (Ico 0 r))
    (hz : ∀ x ∈ Ioo (0:ℝ) r, AnalyticAt ℝ z x)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) {γ δ : ℝ → ℝ → ℂ}
    (hp : ∀ x ∈ Ioo (0:ℝ) r, OrientedPair k Q (z x) (deriv z x) (γ x) (δ x))
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ w, logKernel μ w = metricHeight k Q w - c) :
    ∃ v, ∀ x ∈ Ioo (0:ℝ) r, rayGap (γ x) (δ x) + cumulative μ z x = v := by
  apply constant_on_arc hr
  intro u hu
  have hn := Ioo_mem_nhds hu.1 hu.2
  obtain ⟨U,hU,hh⟩ := flux_local (hz u hu) hk hd hQ hm
    (eventually_of_mem hn hp) hs (Eventually.of_forall he)
  refine ⟨U ∩ Ioo 0 r, inter_mem hU hn,?_⟩
  intro a b hab hsub
  have ha := (hsub (left_mem_Icc.mpr hab)).2
  have hb := (hsub (right_mem_Icc.mpr hab)).2
  rw [cumulative_add hc hi ha.1.le hab hb.2,hh a b hab (hsub.trans inter_subset_left)]
  ring

end HeunSpectralTrees.Planar

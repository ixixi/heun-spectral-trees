module

public import HeunSpectralTrees.Periods.PeriodCharts
import Mathlib.Analysis.Calculus.MeanValue

/-! # Chart transitions lie in a countable family of function germs -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set TopologicalSpace
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t z y : ℂ} {P B : ℂ → ℂ → ℂ}

theorem period_atlas (hk : 0 < k) (Q : ℂ[X]) :
    ∃ A : Set (ℂ → ℂ → ℂ), A.Countable ∧
      ∀ a ∈ regularTriples k Q, ∃ P ∈ A, localPeriodPrimitive k Q P a := by
  let U := fun P => {a | localPeriodPrimitive k Q P a}
  have hu : ∀ P, IsOpen (U P) := by
    intro P
    exact isOpen_iff_mem_nhds.mpr fun _ h => eventually_eventually_nhds.mpr h
  have hc : regularTriples k Q ⊆ ⋃ P, U P := by
    rintro ⟨a,b,c⟩ h
    obtain ⟨P,hP⟩ := triple_primitive hk h
    exact mem_iUnion.mpr ⟨P,hP⟩
  obtain ⟨A,hA,ha⟩ := (HereditarilyLindelofSpace.isLindelof _).elim_countable_subcover U hu hc
  refine ⟨A,hA,?_⟩
  intro a hx
  obtain ⟨P,h₁,h₂⟩ := mem_iUnion₂.mp (ha hx)
  exact ⟨P,h₁,h₂⟩

theorem primitive_transition (hk : 0 < k) (h : (t,z,y) ∈ regularTriples k Q)
    (hp : localPeriodPrimitive k Q P (t,z,y)) (hb : localPeriodPrimitive k Q B (t,z,y)) :
    ∃ n : ℕ, ∀ᶠ s in 𝓝 t, P s z - B s z = P s (denseSeq ℂ n) - B s (denseSeq ℂ n) := by
  obtain ⟨Y,r,hr,hc,he,hY,_⟩ := triple_graph hk h
  have ht : Tendsto (fun a : ℂ × ℂ => (a.1,a.2,Y a)) (𝓝 (t,z)) (𝓝 (t,z,y)) := by
    simpa only [he] using
      (continuous_fst.continuousAt.tendsto.prodMk_nhds
        (continuous_snd.continuousAt.tendsto.prodMk_nhds hc.tendsto))
  unfold localPeriodPrimitive at hp hb
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (hp.and hb))
  have hR := lt_min hr hd
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z hR
  refine ⟨n,?_⟩
  filter_upwards [ball_mem_nhds t hR] with s hs
  have h₁ (u : ℂ) (hu : u ∈ ball z (min r d)) :
      HasDerivAt (fun x => P s x - B s x) 0 u := by
    have he := @hd' (s,u) (by
      rw [Prod.dist_eq]
      exact max_lt ((lt_min_iff.mp hs).2) ((lt_min_iff.mp hu).2))
    have hx := (hY s (ball_subset_ball (min_le_left _ _) hs) u (ball_subset_ball (min_le_left _ _) hu)).1
    simpa using (he.1 hx).fun_sub (he.2 hx)
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z _).isPreconnected
    (fun u hu => (h₁ u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (h₁ u hu).deriv) (mem_ball_self hR) (by rwa [mem_ball,dist_comm])

end HeunSpectralTrees.Periods

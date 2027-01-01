module

public import HeunSpectralTrees.LowRadial.MomentChart
public import HeunSpectralTrees.LowRadial.Vandermonde
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # Continuation of vanishing relations along a transported star -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {A : ℝ → Fin (k+1) → Arm}
  {L : (Fin (k+1) → ℂ) →L[ℂ] ℂ}

theorem transport_zero (X : Fin (k+1) → ℂ) (a : Arm) (n d : ℕ) :
    transported X a (0 : Fin (d+1) → ℂ) n = a.moment n := by
  simp [Arm.moment,transported]

theorem locally_vanishes (hs : StarTransport X A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (htc : ContinuousWithinAt X (Icc 0 1) t) (hi : Function.Injective (X t))
    (hn : ∀ j, X t j ≠ 0) :
    ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] t, Vanishes (A u) L ↔ Vanishes (A t) L := by
  obtain ⟨c,hc,_,hm⟩ := nearby_motion hs ht htc hi hn
  by_cases h : Vanishes (A t) L
  · filter_upwards [hm,hc.eventually (vanishes_transport h (X t) k)] with u hu hu'
    refine iff_of_true (fun n => ?_) h
    simp_rw [hu]
    exact hu' n
  unfold Vanishes at h
  obtain ⟨n,he⟩ := not_forall.mp h
  have hh : Tendsto (fun u j => transported (X t) (A t j) (c u) n)
      (𝓝[Icc (0:ℝ) 1] t) (𝓝 (fun j => (A t j).moment n)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simpa only [transport_zero] using!
      (moment_response (X t) (A t j) k n).1.continuousAt.tendsto.comp hc
  filter_upwards [hm, (L.continuous.continuousAt.tendsto.comp hh).eventually
    (eventually_ne_nhds he)] with u hu hu'
  apply iff_of_false _ (fun h => he (h n))
  intro hv
  have hv' := hv n
  simp_rw [hu] at hv'
  exact hu' hv'

theorem relation_at_zero (hs : StarTransport X A) (hc : ContinuousOn X (Icc 0 1))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (X t))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, X t j ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hv : Vanishes (A t) L) :
    Vanishes (A 0) L := by
  classical
  let f := fun u => if Vanishes (A u) L then (0:ℝ) else 1
  have hfc : ContinuousOn f (Icc (0:ℝ) 1) := by
    intro u hu
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => f u) continuousWithinAt_const ?_ rfl
    filter_upwards [locally_vanishes (L := L) hs hu (hc u hu) (hi u hu) (hn u hu)] with v he
    simp only [f,he]
  by_contra h
  have hhalf : (1/2:ℝ) ∈ Icc (f t) (f 0) := by norm_num [f,hv,h]
  obtain ⟨u,_,hu⟩ := isPreconnected_Icc.intermediate_value ht (by simp) hfc hhalf
  unfold f at hu
  split at hu <;> norm_num at hu

end
end HeunSpectralTrees.LowRadial

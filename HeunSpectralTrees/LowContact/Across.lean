module

public import HeunSpectralTrees.LowContact.MarkedOne
public import HeunSpectralTrees.LowRadial.Propagate

@[expose] public section

/-! # Continuation of relations between different families of arcs -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


namespace Broken
open Metric
variable {k m d : ℕ} {u : Fin (k+1) → ℂ} {ι : Type*} {L : Filter ι}
  {A : Fin (m+1) → Arm} {f : (Fin (m+1) → ℂ) →L[ℂ] ℂ}

theorem integral_transport (h : Vanishes A f) (u : Fin (k+1) → ℂ) (d : ℕ) :
    ∀ᶠ c : Fin (d+1) → ℂ in 𝓝 0, ∀ n, f (fun j => transported u (A j) c n) = 0 := by
  obtain ⟨r,hr⟩ := arm_radius A
  let R := r+1
  have hR : r < R := by dsimp [R]; simp
  filter_upwards [eventually_safe u d (isCompact_closedBall 0 (R:ℝ))] with c hc
  intro n
  refine holomorphic_tests (G := fun z => integrand u n (c,z)) h hR hr ?_
  intro z hz
  exact ((integrand_analytic n (hc z hz)).differentiableAt.comp z
    (show DifferentiableAt ℂ (fun w => (c,w)) z by fun_prop)).differentiableWithinAt

theorem relations {C : ι → Fin (d+1) → ℂ} {B : ι → Fin (m+1) → Arm}
    (hc : Tendsto C L (𝓝 0))
    (hm : ∀ j, ∀ᶠ i in L, ∀ n, (B i j).moment n = transported u (A j) (C i) n)
    (f : (Fin (m+1) → ℂ) →L[ℂ] ℂ) :
    ∀ᶠ i in L, Vanishes (B i) f ↔ Vanishes A f := by
  by_cases h : Vanishes A f
  · filter_upwards [eventually_all.mpr hm,hc.eventually (integral_transport h u d)] with i he he'
    refine iff_of_true (fun n => ?_) h
    simp_rw [he]
    exact he' n
  have h' := h
  unfold Vanishes at h'
  obtain ⟨n,he⟩ := not_forall.mp h'
  have hh : Tendsto (fun i j => transported u (A j) (C i) n)
      L (𝓝 (fun j => (A j).moment n)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simpa only [transport_zero] using!
      (moment_response u (A j) d n).1.continuousAt.tendsto.comp hc
  filter_upwards [eventually_all.mpr hm,(f.continuous.continuousAt.tendsto.comp hh).eventually
    (eventually_ne_nhds he)] with i hi hi'
  apply iff_of_false _ h
  intro hv
  have hv' := hv n
  simp_rw [hi] at hv'
  exact hi' hv'

end Broken

end HeunSpectralTrees.LowContact.Motion

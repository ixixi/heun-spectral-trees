module

public import HeunSpectralTrees.Geometry.MotionOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pasting continuing arcs on an open overlap -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

def appendMotion (x : ℝ) (A B : Marked k → ℝ → ℂ) (q : Marked k) (t : ℝ) :=
  if t < x then A q t else B q t

theorem MotionTo.append (h : MotionTo p γ x A) (hxy : x ≤ y)
    (he : Function.uncurry A =ᶠ[𝓝 (p,x)] Function.uncurry B)
    (hb : ∀ t ∈ Icc x y, MotionRegular p γ t B)
    (hs : MotionSample p γ y (fun q => B q y)) :
    MotionTo p γ y (appendMotion x A B) := by
  let D := appendMotion x A B
  have hl (t : ℝ) (ht : t < x) :
      Function.uncurry A =ᶠ[𝓝 (p,t)] Function.uncurry D := by
    filter_upwards [(continuous_snd.tendsto (p,t)).eventually (Iio_mem_nhds ht)] with q hq
    exact (ite_eq_left hq).symm
  have hr (t : ℝ) (ht : x ≤ t) :
      Function.uncurry B =ᶠ[𝓝 (p,t)] Function.uncurry D := by
    rcases ht.eq_or_lt with rfl | ht
    · filter_upwards [he] with q hq
      by_cases hh : q.2 < x
      · exact hq.symm.trans (ite_eq_left hh).symm
      exact (ite_eq_right hh).symm
    filter_upwards [(continuous_snd.tendsto (p,t)).eventually (Ioi_mem_nhds ht)] with q hq
    exact (ite_eq_right (not_lt.mpr (le_of_lt hq))).symm
  have hs' : MotionSample p γ y (fun q => D q y) := by
    simpa only [D,appendMotion,ite_eq_right (not_lt.mpr hxy)] using hs
  have hw (t : ℝ) (ht : t ∈ Ioc 0 y) : MotionRegular p γ t D := by
    rcases lt_or_ge t x with h' | h'
    · exact (h.station _ ⟨ht.1,h'.le⟩).congr (hl _ h')
    exact (hb _ ⟨h',ht.2⟩).congr (hr _ h')
  refine ⟨h.positive.trans_le hxy,?_,?_,?_,?_,hw,hs'.1,hs'.2.2.1,hs'.2.2.2.1,hs'.2.2.2.2⟩
  · intro t ht
    rcases lt_or_ge t x with h' | h'
    · exact (hl _ h').self_of_nhds.symm.trans (h.base _ h'.le)
    exact (hw _ ⟨h.positive.trans_le h',ht⟩).base_near.self_of_nhds
  · intro t ht
    rcases lt_or_ge t x with h' | h'
    · exact (h.point _ h'.le).congr_of_eventuallyEq (hl _ h').symm
    exact (hw _ ⟨h.positive.trans_le h',ht⟩).regular.self_of_nhds.1
  · have hh : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc x y, ContinuousAt (Function.uncurry D) (q,t) :=
      isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun q t => ContinuousAt (Function.uncurry D) (q,t))
        (fun t ht => (hw t ⟨h.positive.trans_le ht.1,ht.2⟩).regular.mono fun _ hh => hh.1)
    filter_upwards [hh,h.edge,((continuous_id.prodMk (continuous_const (y := x))).tendsto p).eventually he]
      with q hq hq' he'
    have hc : ContinuousOn (D q) (Iic x) := by
      apply hq'.1.congr
      intro t ht
      rcases (show t ≤ x from ht).eq_or_lt with rfl | h'
      · exact (ite_eq_right (lt_irrefl _)).trans he'.symm
      exact ite_eq_left h'
    have hc' : ContinuousOn (D q) (Icc x y) := fun t ht =>
      ((hq _ ht).comp' (f := fun t => (q,t))
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    refine ⟨(hc.union_of_isClosed hc' isClosed_Iic isClosed_Icc).mono ?_,fun t ht => ?_⟩
    · intro t ht
      exact (le_total t x).imp id (fun e => ⟨e,ht⟩)
    · exact (ite_eq_left (ht.trans_lt h.positive)).trans (hq'.2 t ht)
  · intro t ht
    rcases ht.1.eq_or_lt with hu|hu
    · subst t
      have h₁ : Continuous (fun q : Marked k × ℝ × ℝ => q.2.1) := continuous_snd.fst
      have h₂ : Continuous (fun q : Marked k × ℝ × ℝ => q.2.2) := continuous_snd.snd
      filter_upwards [h.local_inj _ ⟨le_rfl,h.positive.le⟩,
        (h₁.tendsto (p,0,0)).eventually (Iio_mem_nhds h.positive),
        (h₂.tendsto (p,0,0)).eventually (Iio_mem_nhds h.positive)] with q hi hx hy hs ht heq
      exact hi hs ht ((ite_eq_left hx).symm.trans (heq.trans (ite_eq_left hy)))
    exact (hw _ ⟨hu,ht.2⟩).local_inj.mono fun _ hh _ _ => hh

end HeunSpectralTrees.Geometry

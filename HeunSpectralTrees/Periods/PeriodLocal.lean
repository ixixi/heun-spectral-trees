module

public import HeunSpectralTrees.Periods.PeriodArc
public import HeunSpectralTrees.Periods.PeriodGroup
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Abel

/-! # Chaining local primitives along a regular arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {z y : ℝ → ℂ} {x : ℝ}

theorem OrdinaryArc.local_exact (h : OrdinaryArc k Q t z y) (hk : 2 ≤ k)
    (hx : x ∈ Icc (0:ℝ) 1) {P : ℂ → ℂ → ℂ} (hP : localPeriodPrimitive k Q P (t,z x,y x)) :
    ∀ᶠ a in 𝓝[Icc 0 1] x, localPeriodPrimitive k Q P (t,z a,y a) ∧
      ∀ᶠ s in 𝓝 t, arcIntegral k t z y a s - arcIntegral k t z y x s =
        P s (z a)-P s (z x) := by
  unfold localPeriodPrimitive at hP
  have ht := h.trace hx
  have hp := ht.eventually (eventually_eventually_nhds.mpr hP)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)]
    with a ha ha'
  have hp' := @he (t,a) (by rw [Prod.dist_eq,dist_self]; exact max_lt hr ha')
  refine ⟨?_,?_⟩
  · simpa [localPeriodPrimitive,shiftedLift,shiftFactor] using hp'
  filter_upwards [h.shift hk,ball_mem_nhds t hr] with s hs hs'
  let D := pathDensity s z (shiftedLift k t s z y)
  have hi {i j : ℝ} (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable D volume i j :=
    (hs.2.1.mono (uIcc_subset_Icc hi hj)).intervalIntegrable
  have hd (b : ℝ) (hb : b ∈ uIcc x a) :
      HasDerivAt (fun u => P s (z u)) (D b) b := by
    have he' := @he (s,b) (by
      rw [Prod.dist_eq]
      have hu : dist b x ≤ dist a x := by
        rw [dist_comm b x,dist_comm a x]
        exact Real.dist_left_le_of_mem_uIcc hb
      exact max_lt hs' (hu.trans_lt ha'))
    have hh := uIcc_subset_Icc hx ha hb
    exact (he'.self_of_nhds (hs.1 b hh)).comp b (h.diff b hh).hasDerivAt
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  change (∫ b in (0:ℝ)..a, D b) - (∫ b in (0:ℝ)..x, D b) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi h₀ hx) (hi hx ha),
    add_sub_cancel_left,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi hx ha)]

theorem represented_transport {A : AddSubgroup (ℂ → ℂ)} {f : ℝ → ℂ → ℂ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝[Icc 0 1] x, representedAt A t (f y-f x)) :
    representedAt A t (f 1 - f 0) := by
  apply isPreconnected_Icc.induction₂ (fun x y => representedAt A t (f y-f x)) h _ _
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · intro x y z _ _ _ h₁ h₂
    exact (h₂.add h₁).congr (EventuallyEq.of_eq (by abel))
  · intro x y _ _ h₁
    exact h₁.neg.congr (EventuallyEq.of_eq (by abel))

end HeunSpectralTrees.Periods

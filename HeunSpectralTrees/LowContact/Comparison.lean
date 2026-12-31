module
public import HeunSpectralTrees.LowContact.Interior
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-! # Propagating identities for the integral of a moving arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Filter MeasureTheory
open scoped Topology Interval

abbrev unit := Icc (0:ℝ) 1
abbrev core := Ioo (0:ℝ) 1

structure Arc where
  z : ℝ → ℂ
  v : ℝ → ℂ
  y : ℝ → ℂ

def Arc.density (a : Arc) (n : ℕ) (s : ℝ) := a.v s * a.y s * a.z s ^ n
def Arc.value (a : Arc) (n : ℕ) := ∫ t in core, a.density n t
def Arc.prefix (a : Arc) (n : ℕ) (s : ℝ) := ∫ t in (0:ℝ)..s, a.density n t

structure Admissible (k : ℕ) (q : ℂ → ℂ) (b : ℂ) (a : Arc) : Prop where
  cont : ContinuousOn a.z unit
  start : a.z 0 = 0
  finish : a.z 1 = b
  left : a.y 0 = 0
  right : a.y 1 = 0
  lift : ContinuousOn a.y core
  deriv : ∀ t ∈ core, HasDerivAt a.z (a.v t) t
  sheet : ∀ t ∈ core, a.y t ^ k = q (a.z t)
  nz : ∀ t ∈ core, a.y t ≠ 0
  int : IntegrableOn (fun s => a.v s * a.y s) core

variable {k : ℕ} {q : ℂ → ℂ} {b : ℂ} {a : Arc}

theorem Admissible.integrable (h : Admissible k q b a) (n : ℕ) :
    IntervalIntegrable (a.density n) volume 0 1 := by
  have ht : IntervalIntegrable (fun s => a.v s * a.y s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h.int
  exact ht.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact h.cont.pow n)

theorem Arc.full (a : Arc) (n : ℕ) : a.prefix n 1 = a.value n := by
  rw [Arc.prefix,value,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem Admissible.increment (h : Admissible k q b a) (n : ℕ)
    {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit)
    {F : ℝ → ℂ} (hc : ContinuousOn F (uIcc x y))
    (hd : ∀ t ∈ Ioo (min x y) (max x y), HasDerivAt F (a.density n t) t) :
    a.prefix n y - a.prefix n x = F y - F x := by
  have aux : ∀ r ∈ unit, ∀ t ∈ unit, IntervalIntegrable (a.density n) volume r t := by
    intro r hr t ht
    exact (h.integrable n).mono_set (by
      rw [uIcc_of_le zero_le_one]
      exact uIcc_subset_Icc hr ht)
  have e := intervalIntegral.integral_add_adjacent_intervals
    (aux _ ⟨le_rfl,zero_le_one⟩ x hx) (aux x hx y hy)
  unfold Arc.prefix
  rw [← e,add_sub_cancel_left]
  rcases le_total x y with hxy|hxy
  · rw [uIcc_of_le hxy] at hc
    rw [min_eq_left hxy,max_eq_right hxy] at hd
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hc hd (aux _ hx _ hy)
  · rw [uIcc_of_ge hxy] at hc
    rw [min_eq_right hxy,max_eq_left hxy] at hd
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hc hd (aux _ hy _ hx),neg_sub]

variable {ι : Type*} {L : Filter ι}

theorem propagate {g : ι → ℕ → ℝ → ℂ}
    (hg : ∀ x ∈ unit, ∀ᶠ y in 𝓝[unit] x, ∀ᶠ i in L, ∀ n, g i n x = g i n y) :
    ∀ᶠ i in L, ∀ n, g i n 0 = g i n 1 := by
  refine isPreconnected_Icc.induction₂ (s := unit)
    (fun x y => ∀ᶠ i in L, ∀ n, g i n x = g i n y) hg ?_ ?_
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · intro x y z _ _ _ h h'
    exact (h.and h').mono fun i e n => (e.1 n).trans (e.2 n)
  · intro x y _ _ h
    exact h.mono fun i e n => (e n).symm

theorem segment_inside {x : ℝ} (hx : x ∈ unit) {U : Set ℝ} (hU : U ∈ 𝓝[unit] x) :
    ∀ᶠ y in 𝓝[unit] x, y ∈ unit ∧ uIcc x y ⊆ U := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhdsWithin_iff.mp hU
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)]
    with y hy he
  refine ⟨hy,fun z hz => h ⟨?_,uIcc_subset_Icc hx hy hz⟩⟩
  exact (convex_ball x ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) he hz

end HeunSpectralTrees.LowContact.Motion

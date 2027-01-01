module

public import HeunSpectralTrees.Finite.LowChoice
public import HeunSpectralTrees.Finite.LowRadialArea
public import HeunSpectralTrees.LowContact.ContactState

@[expose] public section

/-! # Tracking the original labels through a possible exchange -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial LowContact.Motion LowContact.Motion.Broken
open scoped Real

noncomputable section

variable {k : ℕ} {A : ℝ → Fin (k+1) → Arm} {X Q : ℝ → Fin (k+1) → ℂ} {C : ℂ}

def Prescribed (op : Operation k) (q : Fin (k+1) → ℂ) :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ i, ∃ a : ℝ, 0 < a ∧ Acts k op (radialVector q 0) i = c*a

def Primary (a : Fin (k+1) → Arm) (q : Fin (k+1) → ℂ) (C : ℂ) :=
  Good q ∧ Matches none a q C

def ContactAt (x : Fin (k+1) → ℂ) := ∃ i j, i ≠ j ∧ SameDirection (x i) (x j)

def Branch (a : Fin (k+1) → Arm) (q : Fin (k+1) → ℂ) (C : ℂ) :=
  Primary a q C ∨ (k = 4 ∧ ∃ i b, Good (swapLog q i) ∧
    Matches (some (b,i)) a (swapLog q i) C)

structure PathData (X Q : ℝ → Fin (k+1) → ℂ) (A : ℝ → Fin (k+1) → Arm) (C : ℂ) : Prop where
  order : k = 3 ∨ k = 4
  hc : ContinuousOn X unit
  hq : Continuous Q
  initial : Q 0 = regular k
  logs : ∀ t ∈ unit, ∀ i, Complex.exp (Q t i) = X t i
  hull : ∀ t ∈ unit, (0:ℂ) ∈ interior (convexHull ℝ (range (X t)))
  hi : ∀ t ∈ unit, Function.Injective (X t)
  hs : StarTransport X A
  scale : C ≠ 0
  start : Matches none (A 0) (Q 0) C
  lengths : ∀ t ∈ unit, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, ∃ a : ℝ, 0 < a ∧
    (A t i).moment 0 * phaseWeight i = c*a
  contacts : {t ∈ unit | ContactAt (X t)}.Finite

namespace PathData

variable (h : PathData X Q A C)
include h

theorem pos : 0 < k := by have := h.order; omega

theorem index : 1 < k := by have := h.order; omega

theorem prescribed {t : ℝ} (ht : t ∈ unit) {q : Fin (k+1) → ℂ} {op : Operation k}
    (hm : Matches op (A t) q C) : Prescribed op q := by
  obtain ⟨c,hc,he⟩ := h.lengths t ht
  have hp := mul_ne_zero h.scale (scalar_ne q)
  refine ⟨c/(C*scalar q),div_ne_zero hc hp,fun i => ?_⟩
  obtain ⟨a,ha,he'⟩ := he i
  refine ⟨a,ha,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hp,mul_comm,← hm,he']

theorem sorted {t : ℝ} (ht : t ∈ unit) (hg : ∀ i, 0 ≤ gap (Q t) i) :
    Good (Q t) ∧ ∀ i, gap (Q t) i < π := by
  have hu := tip_gap (h.hull t ht) (Equiv.refl _) (h.logs t ht) hg
  exact ⟨⟨fun i => ⟨hg i,(hu i).le⟩,fun i j he =>
    h.hi t ht (((h.logs t ht i).symm.trans he).trans (h.logs t ht j))⟩,hu⟩

theorem start_primary : Primary (A 0) (Q 0) C := by
  refine ⟨(h.sorted (by simp [unit]) ?_).1,h.start⟩
  intro i
  rw [h.initial,gap_regular]
  positivity

theorem propagate {u v : ℝ} (hv : Icc u v ⊆ unit) (huv : u < v)
    (ho : InOrderOn Q u v) (ha : Primary (A u) (Q u) C) : Primary (A v) (Q v) C := by
  have hg (t) (ht : t ∈ Icc u v) := (h.sorted (hv ht) (ho.nonneg t ht)).1
  have hv' := right_mem_Icc.mpr huv.le
  exact ⟨hg v hv',(matches_on h.index h.hs hv isPreconnected_Icc h.hc h.hq.continuousOn hg
    (Equiv.refl _) (fun t ht j => (h.logs t (hv ht) j).symm)
    (left_mem_Icc.mpr huv.le) hv').mp ha.2⟩

end PathData
end
end HeunSpectralTrees.Finite.Low

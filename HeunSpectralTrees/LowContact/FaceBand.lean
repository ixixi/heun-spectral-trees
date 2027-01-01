module

public import HeunSpectralTrees.LowContact.FaceMiddle

@[expose] public section

/-! # One common interval for the two prescribed labels -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Pole → ℂ} {i : Pole}

theorem mid_limits {i j : Pole} {x t : ℝ} (hQ : Good Q) (ht : t ∈ core)
    (he : LowRadial.tilt Q i j = (π-π*x)/2) :
    bankAngle Q i j t ∈ Icc (min (x-1) 0) (max (x-1) 0) := by
  have hv : -2*LowRadial.tilt Q i j/π = x-1 := by
    rw [he,div_eq_iff pi_pos.ne'];ring
  rcases le_total x 1 with hx|hx
  · have hh := bankAngle_neg hQ ht.1
      (show 0 ≤ LowRadial.tilt Q i j by rw [he];nlinarith [pi_pos])
    rw [hv] at hh
    rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    exact hh
  have hh := bankAngle_pos hQ ht.1
    (show LowRadial.tilt Q i j ≤ 0 by rw [he];nlinarith [pi_pos])
  rw [hv] at hh
  rw [min_eq_right (by linarith),max_eq_left (by linarith)]
  exact hh

theorem split_first (hQ : Good Q) {t : ℝ} (ht : t ∈ core) :
    totalAngle Q i t = bankAngle Q i (second i) t + bankAngle Q i (third i) t +
      bankAngle Q i (fourth i) t + bankAngle Q i (fifth i) t := by
  rw [totalAngle,cyclic_five _ i,bank_self hQ i ht,zero_add]

theorem split_second (hQ : Good Q) {t : ℝ} (ht : t ∈ core) :
    totalAngle Q (second i) t = bankAngle Q (second i) i t +
      bankAngle Q (second i) (third i) t + bankAngle Q (second i) (fourth i) t +
      bankAngle Q (second i) (fifth i) t := by
  rw [totalAngle,cyclic_five _ i,bank_self hQ (second i) ht,add_zero]

namespace Face
variable (d : Face Q i)
include d

theorem common :
    ∃ l u : ℝ, u-l < 4 ∧ ∀ t ∈ core,
      totalAngle Q i t ∈ Icc l u ∧ totalAngle Q (second i) t ∈ Icc l u := by
  obtain ⟨l,hl⟩ := tied_step (by decide) d.good d.left
  refine ⟨l+(opening Q (second i)-1)+min (frontSpan Q i-1) 0,
    l+1+max (frontSpan Q i-1) 0+(1-opening Q (fifth i)),?_,?_⟩
  · have h₁ := d.front.1
    have h₂ := d.rear.1
    have h₃ := d.front_pos
    have h₄ := d.rear_pos
    have h₅ := d.span_sum
    rcases le_total (frontSpan Q i-1) 0 with h|h
    · rw [min_eq_left h,max_eq_right h];linarith
    rw [min_eq_right h,max_eq_left h];linarith
  intro t ht
  obtain ⟨⟨a,b⟩,⟨c,e⟩⟩ := hl t ht
  rw [split_first d.good ht,split_second d.good ht]
  constructor
  · obtain ⟨f,g⟩ := d.front₁.front_steps d.good ht
    obtain ⟨h,j⟩ := d.rear.back_steps d.good ht
    obtain ⟨m,n⟩ := mid_limits d.good ht d.mid_left
    constructor <;> linarith [d.front₁.front.1,d.rear.back.2]
  obtain ⟨f,g⟩ := d.front.front_steps d.good ht
  obtain ⟨h,j⟩ := d.rear₂.back_steps d.good ht
  obtain ⟨m,n⟩ := mid_limits d.good ht (mid_right Q i)
  constructor <;> linarith [d.front.front.1,d.rear₂.back.2]

end Face

end Broken
end HeunSpectralTrees.LowContact.Motion

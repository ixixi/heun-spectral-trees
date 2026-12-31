module

public import HeunSpectralTrees.Main.TipOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An open angular gap contains no initial direction -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Complex Filter Set Polynomial
open scoped Topology Real
variable {k d : ℕ} {Q : ℂ[X]} {ξ : ℂ}
    {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ}

def liftedAngle (d : ℕ) (α : ℕ → ℝ) (j : ℕ) : ℝ :=
  2*π*turnLift d α j

theorem TurnOrder.lift (h : TurnOrder d α) :
    StrictMonoOn (liftedAngle d α) (Icc 0 d) :=
  fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left (h hx hy hxy) (by positivity)

theorem TurnOrder.step_bounds (h : TurnOrder d α) (i : Fin d) :
    liftedAngle d α 0 ≤ liftedAngle d α i.val ∧
    liftedAngle d α i.val < liftedAngle d α (i.val+1) ∧
    liftedAngle d α (i.val+1) ≤ liftedAngle d α 0 + 2*π := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have h₀ : 0 ∈ Icc 0 d := ⟨le_rfl,hd.le⟩
  have hi : i.val ∈ Icc 0 d := ⟨Nat.zero_le _,i.isLt.le⟩
  have hj : i.val+1 ∈ Icc 0 d := ⟨Nat.zero_le _,i.isLt⟩
  refine ⟨h.lift.monotoneOn h₀ hi hi.1,h.lift hi hj (Nat.lt_succ_self _),?_⟩
  have he := h.lift.monotoneOn hj (right_mem_Icc.mpr hd.le) hj.2
  simpa only [liftedAngle,turn_wrap hd,mul_add,mul_one] using he

theorem TurnOrder.radius (h : TurnOrder d α) (i : Fin d) :
    0 < tipRadius α i ∧ tipRadius α i ≤ π := by
  obtain ⟨ha,hb,hc⟩ := h.step_bounds i
  unfold liftedAngle at *
  unfold tipRadius
  constructor <;> linarith

theorem tip_left_eq (α : ℕ → ℝ) (i : Fin d) :
    tipMiddle α i - tipRadius α i = liftedAngle d α i.val := by
  unfold tipMiddle tipRadius liftedAngle
  ring

theorem tip_right_eq (α : ℕ → ℝ) (i : Fin d) :
    tipMiddle α i + tipRadius α i = liftedAngle d α (i.val+1) := by
  unfold tipMiddle tipRadius liftedAngle
  ring

theorem TipOrder.no_inside (h : TipOrder k Q ξ d Γ α β) (i : Fin d)
    {u : ℝ} (hu : u ∈ Ioo (liftedAngle d α i.val) (liftedAngle d α (i.val+1)))
    {γ : ℝ → ℂ} (hγ : IsShortestRay k Q ξ γ) :
    phase u ≠ initialDirection ξ γ := by
  obtain ⟨j,hj⟩ := Γ.surjective ⟨γ,hγ⟩
  have he : phase (liftedAngle d α j.val) = initialDirection ξ γ := by
    simpa only [hj,liftedAngle] using h.initial j
  rw [← he]
  obtain ⟨ha,_,hc⟩ := h.departures.step_bounds i
  obtain ⟨hx,hy,hz⟩ := h.departures.step_bounds j

  rcases le_or_gt j.val i.val with hji|hji
  · have hh := h.departures.lift.monotoneOn (show j.val ∈ Icc 0 d from
      ⟨Nat.zero_le _,j.isLt.le⟩) ⟨Nat.zero_le _,i.isLt.le⟩ hji
    exact phase_gap_ne ⟨sub_pos.mpr (hh.trans_lt hu.1),by linarith [hu.2]⟩
  · have hh := h.departures.lift.monotoneOn (show i.val+1 ∈ Icc 0 d from
      ⟨Nat.zero_le _,i.isLt⟩) ⟨Nat.zero_le _,j.isLt.le⟩ (show i.val+1 ≤ j.val from hji)
    exact Ne.symm (phase_gap_ne ⟨sub_pos.mpr (hu.2.trans_le hh),by linarith [hu.1]⟩)

theorem TurnOrder.middle_ne (h : TurnOrder d α) {i j : Fin d} (hij : i < j) :
    phase (tipMiddle α i) ≠ phase (tipMiddle α j) := by
  have hi := (h.radius i).1
  have hj := (h.radius j).1
  have hh := h.lift.monotoneOn (show i.val+1 ∈ Icc 0 d from
    ⟨Nat.zero_le _,i.isLt⟩) ⟨Nat.zero_le _,j.isLt.le⟩ (show i.val+1 ≤ j.val from hij)
  apply Ne.symm
  apply phase_gap_ne
  constructor <;> linarith [tip_left_eq α i,tip_left_eq α j,tip_right_eq α i,tip_right_eq α j,
    (h.step_bounds i).1,(h.step_bounds j).2.2]

theorem TurnOrder.midpoints (h : TurnOrder d α) :
    Function.Injective (fun i : Fin d ↦ phase (tipMiddle α i)) := by
  intro i j he
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (h.middle_ne h' he).elim
  · exact h'
  · exact (h.middle_ne h' he.symm).elim

end HeunSpectralTrees.Planar

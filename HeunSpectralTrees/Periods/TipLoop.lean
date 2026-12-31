module

public import HeunSpectralTrees.Periods.StartEta
public import HeunSpectralTrees.Periods.CompactPF
public import HeunSpectralTrees.Periods.Chord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A compact projected loop and two lifts of the initial joint -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t v w s : ℂ} {G F : ℂ → ℂ} {x r R : ℝ}

def loopU (v g : ℂ) (x : ℝ) := chord v x * g

def loopZ (k : ℕ) (t v g : ℂ) (x : ℝ) := t + (loopU v g x)^k

def loopY (k : ℕ) (t v g : ℂ) (F : ℂ → ℂ) (x : ℝ) :=
  loopU v g x * F (loopZ k t v g x)

theorem loop_contDiff (k : ℕ) (t v g : ℂ) : ContDiff ℝ 1 (loopZ k t v g) := by
  unfold loopZ loopU chord
  have hc : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

theorem loop_ne (hv : ‖v‖ = 1) (hb : v^2 ≠ 1)
    (hg : G t ^ k = w-t) (hn : w-t ≠ 0) (hx : x ∈ Icc (0:ℝ) 1) :
    loopZ k t v (G t) x - t ≠ 0 := by
  rw [loopZ,add_sub_cancel_left,loopU,mul_pow,hg]
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  refine mul_ne_zero (pow_ne_zero _ ?_) hn
  rcases hx.1.eq_or_lt with h|h
  · subst x; simp [hv']
  rcases hx.2.eq_or_lt with g|g
  · subst x; simp
  exact chord_ne_zero hv hb ⟨h,g⟩

theorem loop_bound (hv : ‖v‖ = 1) (hb : v^2 ≠ 1)
    (hg : G t ^ k = w-t) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖loopZ k t v (G t) x - t‖ ≤ ‖w-t‖ := by
  rw [loopZ,add_sub_cancel_left,loopU,mul_pow,hg,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (chord_norm_le hv hb hx))

theorem loop_region (hv : ‖v‖ = 1) (hb : v^2 ≠ 1)
    (hg : G t ^ k = w-t) (hw : w ∈ closedBall t R) (hx : x ∈ Icc (0:ℝ) 1) :
    loopZ k t v (G t) x ∈ closedBall t R := by
  rw [mem_closedBall,dist_eq_norm] at hw ⊢
  exact (loop_bound hv hb hg hx).trans hw

theorem loop_cover (hv : ‖v‖ = 1) (hb : v^2 ≠ 1)
    (hg : G t ^ k = w-t) (hw : w ∈ closedBall t R)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z * F z ^ k = 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    Q.eval (loopZ k t v (G t) x) * (loopY k t v (G t) F x)^k =
      loopZ k t v (G t) x - t := by
  have h := (hf _ (loop_region hv hb hg hw hx)).2
  rw [loopY,mul_pow,mul_left_comm,h,mul_one,loopZ,add_sub_cancel_left]

theorem loopY_continuous (hv : ‖v‖ = 1) (hb : v^2 ≠ 1)
    (hg : G t ^ k = w-t) (hw : w ∈ closedBall t R)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z * F z ^ k = 1) :
    ContinuousOn (loopY k t v (G t) F) (Icc 0 1) := by
  have hu : Continuous (loopU v (G t)) := by unfold loopU chord; fun_prop
  have hz := (loop_contDiff k t v (G t)).continuous
  intro x hx
  exact (hu.continuousAt.mul ((hf _ (loop_region hv hb hg hw hx)).1.continuousAt.comp'
    (f := loopZ k t v (G t)) hz.continuousAt)).continuousWithinAt

theorem loop_base (hvk : (v^2)^k = 1) (hg : G t ^ k = w-t) :
    loopZ k t v (G t) 0 = w ∧ loopZ k t v (G t) 1 = w := by
  simp [loopZ,loopU,mul_pow,hvk,hg]

end HeunSpectralTrees.Periods

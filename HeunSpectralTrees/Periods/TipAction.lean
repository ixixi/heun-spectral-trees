module

public import HeunSpectralTrees.Periods.MoveIntegral
public import HeunSpectralTrees.Periods.MoveTip

/-! # The derivative of an outgoing arc at the moving endpoint -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {w t s : ℂ} {G F : ℂ → ℂ} {r : ℝ}

def tipAction (k : ℕ) (w : ℂ) (G F : ℂ → ℂ) (s : ℂ) :=
  ∫ x, omegaDensity (tipZ k w s) (tipY k w G F s) x ∂pathMeasure

def tipC (k : ℕ) (w : ℂ) (G F : ℂ → ℂ) (s : ℂ) :=
  (k:ℂ)⁻¹ * ∫ x, pathDensity s (tipZ k w s) (tipY k w G F s) x ∂pathMeasure

theorem tipC_eq (hk : 0 < k) (hw : w-s ≠ 0) (G F : ℂ → ℂ) :
    tipC k w G F s = ∫ x, tipEta k w G F s x ∂pathMeasure := by
  rw [tipC,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  exact tip_eta hk hw G F hx.1

theorem tip_change_continuous
    (hg : ∀ u ∈ closedBall t r, HasDerivAt G (-(k:ℂ)⁻¹ * G u/(w-u)) u)
    (hf : ∀ u ∈ closedBall t r, ∀ x ∈ Icc (0:ℝ) 1, AnalyticAt ℂ F (tipZ k w u x)) :
    ContinuousOn (Function.uncurry (tipOmega k w G F)) (closedBall t r ×ˢ Icc (0:ℝ) 1) ∧
    ContinuousOn (Function.uncurry (tipChange k w G F)) (closedBall t r ×ˢ Icc (0:ℝ) 1) ∧
    ContinuousOn (Function.uncurry (tipEta k w G F)) (closedBall t r ×ˢ Icc (0:ℝ) 1) := by
  have hz : Continuous (fun p : ℂ × ℝ => tipZ k w p.1 p.2) := by unfold tipZ; fun_prop
  have hc (p : ℂ × ℝ) (hp : p ∈ closedBall t r ×ˢ Icc (0:ℝ) 1) :
      ContinuousAt (fun q : ℂ × ℝ => G q.1) p ∧
      ContinuousAt (fun q : ℂ × ℝ => F (tipZ k w q.1 q.2)) p ∧
      ContinuousAt (fun q : ℂ × ℝ => deriv F (tipZ k w q.1 q.2)) p :=
    ⟨(hg _ hp.1).continuousAt.comp continuous_fst.continuousAt,
      (hf _ hp.1 _ hp.2).continuousAt.comp' (f := fun q : ℂ × ℝ => tipZ k w q.1 q.2) hz.continuousAt,
      (hf _ hp.1 _ hp.2).deriv.continuousAt.comp' (f := fun q : ℂ × ℝ => tipZ k w q.1 q.2) hz.continuousAt⟩
  refine ⟨?_,?_,?_⟩ <;> intro p hp <;> apply ContinuousAt.continuousWithinAt
  · obtain ⟨hu,hv,_⟩ := hc p hp
    exact ((show ContinuousAt (fun q : ℂ × ℝ =>
      (k:ℂ)*(q.2:ℂ)^k*(w-q.1)) p by fun_prop).mul hu).mul hv
  · obtain ⟨hu,hv,hw⟩ := hc p hp
    have h₁ : ContinuousAt (fun q : ℂ × ℝ => -(k+1:ℂ)*(q.2:ℂ)^k) p := by fun_prop
    have h₂ : ContinuousAt (fun q : ℂ × ℝ => (k:ℂ)*(q.2:ℂ)^k*(w-q.1)) p := by fun_prop
    have h₃ : ContinuousAt (fun q : ℂ × ℝ => (1-(q.2:ℂ)^k)) p := by fun_prop
    exact ((h₁.mul hu).mul hv).add (((h₂.mul hu).mul h₃).mul hw)
  · exact (hc p hp).1.mul (hc p hp).2.1

theorem tip_derivative (hk : 0 < k)
    (hw : ∀ u ∈ closedBall t r, w-u ≠ 0)
    (hg : ∀ u ∈ closedBall t r, HasDerivAt G (-(k:ℂ)⁻¹ * G u/(w-u)) u)
    (hf : ∀ u ∈ closedBall t r, ∀ x ∈ Icc (0:ℝ) 1, AnalyticAt ℂ F (tipZ k w u x))
    (hs : s ∈ ball t r) :
    HasDerivAt (tipAction k w G F) (-tipC k w G F s) s := by
  obtain ⟨ho,hd,he⟩ := tip_change_continuous hg hf
  have hs' := ball_subset_closedBall hs
  have hx : ContinuousOn (tipChange k w G F s) (Icc 0 1) :=
    hd.comp (f := fun x => (s,x)) (by fun_prop) fun _ h => ⟨hs',h⟩
  have hy : ContinuousOn (tipEta k w G F s) (Icc 0 1) :=
    he.comp (f := fun x => (s,x)) (by fun_prop) fun _ h => ⟨hs',h⟩
  have hz := action_boundary_zero (H := fun x : ℝ =>
    (x:ℂ)*(1-(x:ℂ)^k)*G s*F (tipZ k w s x))
    hx hy (fun x h => tip_boundary hk G (hf _ hs' x h).differentiableAt) (by simp)
  rw [tipC_eq hk (hw s hs'),← hz]
  unfold tipAction
  simp_rw [tip_omega hk]
  exact action_diff_integral ho hd
    (fun u hu x hx => tip_change hk (hw _ hu) (hg _ hu) (hf _ hu x hx).differentiableAt) hs

end HeunSpectralTrees.Periods

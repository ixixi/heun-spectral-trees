module

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import HeunSpectralTrees.LowRadial.Approximation
public import HeunSpectralTrees.LowRadial.Angle
public import HeunSpectralTrees.LowRadial.Induction

@[expose] public section

/-! # From the two-ray configurations to all admissible lifted arguments -/

namespace HeunSpectralTrees.LowRadial
open Complex Real Set Filter Topology InnerProductSpace
open HeunSpectralTrees.Finite HeunSpectralTrees.Finite.Low
open scoped ComplexConjugate
noncomputable section

variable {k : ℕ} {R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ}

def RightHalf (R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ) :=
  ∀ P, Good P → ∀ i, 0 < (phaseAngle k * conj (R P i) * R P (i+1)).re

def turn (R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ) (i : Fin (k+1)) (P : Fin (k+1) → ℂ) :=
  branch k (R P i) (R P (i+1))

def SmoothPeriods (R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ) :=
  ∀ i, DifferentiableOn ℂ (fun P => R P i) (tube k)

def ContinuousPeriods (R : (Fin (k+1) → ℂ) → Fin (k+1) → ℂ) :=
  ∀ i, ContinuousOn (fun P => R P i) {P | Good P}

theorem turn_cont (hc : ContinuousPeriods R) (hr : RightHalf R) (i : Fin (k+1)) :
    ContinuousOn (turn R i) {P | Good P} := by
  have hn (P) (hp : Good P) : R P i ≠ 0 := (halfplane_ne (hr _ hp i)).1
  have hz : ContinuousOn (fun P => phaseAngle k * (R P (i+1)/R P i)) {P | Good P} :=
    continuousOn_const.mul ((hc _).div (hc _) hn)
  intro P hp
  have he := (Complex.continuousAt_arg (Or.inl (rotated_pos (hr P hp i)))).tendsto.comp
    (hz P hp).tendsto
  exact tendsto_const_nhds.sub he

theorem turn_harmonic (hk : k = 3 ∨ k = 4) (hc : ContinuousPeriods R)
    (hd : SmoothPeriods R) (hr : RightHalf R) (r : Fin (k+1)) :
    OnStrips (turn R r) := by
  intro Q hQ i j hij _ _ z hz
  have hp := hr _ (good_inside hQ hij hz) r
  have hk' : 3 ≤ k := by omega
  let G (ζ : ℂ) := phaseAngle k * (R (slide Q i j ζ) (r+1)/R (slide Q i j ζ) r)
  have ha : AnalyticAt ℂ G z := analyticAt_const.mul
    ((analytic_slide hk' (hc (r+1)) (hd (r+1)) hQ hij z hz).div
      (analytic_slide hk' (hc r) (hd r) hQ hij z hz) (halfplane_ne hp).1)
  have hl : AnalyticAt ℂ (Complex.log ∘ G) z :=
    (analyticAt_clog (show G z ∈ slitPlane from Or.inl (rotated_pos hp))).comp ha
  have he : turn R r ∘ slide Q i j = (fun _ => angle k) - imCLM ∘ Complex.log ∘ G := by
    funext y
    simp only [turn,branch,Function.comp_apply,G,Pi.sub_apply,imCLM_apply,log_im]
  rw [he]
  exact HarmonicAt.sub (harmonicAt_const _) (hl.harmonicAt.comp_CLM imCLM)

theorem angular (hk : k = 3 ∨ k = 4) (hc : ContinuousPeriods R)
    (hd : SmoothPeriods R) (hr : RightHalf R)
    (hv : ∀ P, Good P → Vertex P → Clockwise (R P)) (Q) (hQ : Good Q) :
    Clockwise (R Q) := by
  intro r
  apply (branch_positive hk (hr Q hQ r)).mp
  exact transfer (turn_cont hc hr r)
    ⟨angle k-π/2,fun P hP => (branch_range (hr P hP r)).1.le⟩
    (turn_harmonic hk hc hd hr r)
    (fun P hP hv' => (branch_positive hk (hr P hP r)).mpr (hv P hP hv' r)) Q hQ

end
end HeunSpectralTrees.LowRadial

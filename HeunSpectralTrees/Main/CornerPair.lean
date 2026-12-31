module

public import HeunSpectralTrees.Main.CornerWinner
public import HeunSpectralTrees.Main.CornerArc
public import HeunSpectralTrees.Main.ArmChart
import Mathlib.Tactic.Ring

/-! # Ordered rays and exact angular increment along a half-arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {F : LocalRay k Q t → ℂ → ℂ}
    {i j : LocalRay k Q t}

theorem quotient_phase (a b : ℂ) :
    unitDirection (exp b) / unitDirection (exp a) = phase (b.im-a.im) := by
  have e (z : ℂ) : unitDirection (exp z) = phase z.im := by
    rw [unitDirection,norm_exp,ofReal_exp,← exp_sub,phase]
    congr 1
    exact Complex.ext (by simp) (by simp)
  rw [e,e,phase_sub]

theorem moving_phase {z : ℂ} {u : ℝ} {γ δ : ℝ → ℂ} (hF : SideField k Q t F)
    (he : actionChart (F i) (F j) t z = (u:ℂ)*I)
    (hγ : exp (F j z) = terminalCoefficient γ) (hδ : exp (F i z) = terminalCoefficient δ)
    (hi : ‖terminalDirection i.val‖ = 1) (hj : ‖terminalDirection j.val‖ = 1) :
    phase (exitAngle i j-u) = terminalDirection γ / terminalDirection δ := by
  have hh := congrArg Complex.im he
  simp only [actionChart,sub_im,mul_im,I_im,I_re,ofReal_im,ofReal_re,
    mul_one,mul_zero,add_zero] at hh
  rw [phase_sub,exitAngle,gapAngle_phase hi hj]
  unfold terminalDirection
  rw [← hγ,← hδ,← hF.terminal,← hF.terminal,quotient_phase,quotient_phase,← phase_sub]
  congr 1
  rw [← hh]
  ring

variable [Finite (LocalRay k Q t)]

theorem SideField.oriented (hF : SideField k Q t F)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hr : RegularCorner F t) (hs : IsSide F t i j) :
    ∀ᶠ z in 𝓝 t, ∀ v : ℂ, ∀ u : ℝ, 0 < u →
      actionChart (F i) (F j) t z = (u:ℂ)*I →
      (deriv (F i) z-deriv (F j) z)*v = I →
      ∃ γ δ, OrientedPair k Q z v γ δ ∧
        phase (exitAngle i j-u) = terminalDirection γ / terminalDirection δ := by
  filter_upwards [hF.pair hk hd hQ hm hr hs,hF.moving,
    Q.continuous.continuousAt.eventually_ne ht] with z hz hv hq v u hu he hI
  have ho : OnHalf F t i j z := by simp [OnHalf,he,hu]
  obtain ⟨δ,γ,hδ,hγ,h₁,h₂,h₃⟩ := hz ho
  refine ⟨γ,δ,⟨hq,hγ,hδ,fun η hη ↦ (h₃ η hη).symm,?_⟩,moving_phase hF he h₂ h₁
    (i.property.terminal_directions hk hd hQ hm).1 (j.property.terminal_directions hk hd hQ hm).1⟩
  rw [(hv i δ hδ h₁).deriv,(hv j γ hγ h₂).deriv] at hI
  rw [show (rayMoment γ z - rayMoment δ z)/(k:ℂ)*v = -I by rw [← hI,div_eq_mul_inv]; ring]
  simp

end HeunSpectralTrees.Planar

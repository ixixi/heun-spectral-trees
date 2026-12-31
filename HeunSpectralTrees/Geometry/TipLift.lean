module

public import HeunSpectralTrees.Geometry.TipTraceEnd
public import HeunSpectralTrees.Main.CornerPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixing the lift of the terminal gap, including the full turn -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

variable {θ ε R x : ℝ} {F G₀ : ℂ}

theorem lift_limit {D L : ℝ} {u v : ι → ℝ}
    (hd : D ∈ Ioc 0 1) (he : phase (2*π*D) = phase L)
    (hu : Tendsto u l (𝓝 L)) (hu' : ∀ᶠ i in l, u i < L)
    (hv : ∀ᶠ i in l, v i ∈ Ioo 0 1 ∧ phase (2*π*v i) = phase (u i)) :
    Tendsto v l (𝓝 D) := by
  have hp := Real.two_pi_pos
  have hc := (hu.sub_const L).const_add (2*π*D)
  rw [sub_self,add_zero] at hc
  have hD := mul_pos hp hd.1
  have hw := (hc.eventually_const_lt hD).and hu'
  have h := hc.div_const (2*π)
  rw [mul_div_cancel_left₀ _ hp.ne'] at h
  apply h.congr'
  filter_upwards [hw,hv] with i hi hj
  have hd' := mul_le_mul_of_nonneg_left hd.2 hp.le
  have he' := phase_inj_of_Ioo
    (show 2*π*D+(u i-L) ∈ Ioo 0 (2*π) from ⟨hi.1,by linarith [hi.2]⟩)
    (show 2*π*v i ∈ Ioo 0 (2*π) from ⟨mul_pos hp hj.1.1,by simpa using mul_lt_mul_of_pos_left hj.1.2 hp⟩)
    (by rw [phase_add,he,phase_sub,hj.2,mul_div_cancel₀ _ (phase_ne _)])
  rw [he',mul_div_cancel_left₀ _ hp.ne']

theorem TipPair.phase_limit (ho : TipOrder k Q ξ d Γ α β) (i : Fin d)
    (h : TipPair k Q ξ (tipMiddle α i) (Γ (nextFin i)).val (Γ i).val f g F G₀)
    {z : ι → ℂ} {A B : ι → ℝ → ℂ} {r : ι → ℝ}
    (hz : Tendsto z l (towardAngle (tipMiddle α i)))
    (hc : ∀ᶠ x in l, Complex.exp (f (z x)) = terminalCoefficient (A x) ∧
      Complex.exp (g (z x)) = terminalCoefficient (B x))
    (hr : ∀ᶠ x in l, r x ∈ Ioo 0 1 ∧
      phase (2*π*r x) = terminalDirection (A x) / terminalDirection (B x)) :
    Tendsto r l (𝓝 (turnLift d β (i.val+1)-turnLift d β i.val)) := by
  have hd : turnLift d β (i.val+1)-turnLift d β i.val ∈ Ioc 0 1 := by
    obtain ⟨h₁,_,h₂⟩ := ho.arrivals.step_bounds i
    unfold liftedAngle at h₁ h₂
    refine ⟨ho.arrivals.step i,(mul_le_mul_iff_right₀ Real.two_pi_pos).mp ?_⟩
    rw [mul_sub]
    linarith
  have he : phase (2*π*(turnLift d β (i.val+1)-turnLift d β i.val)) = phase (F-G₀).im := by
    rw [mul_sub,phase_sub,ho.terminal_next,ho.terminal]
    unfold terminalDirection
    rw [← h.first,← h.second,quotient_phase,Complex.sub_im]
  have hu := (Complex.continuous_im.tendsto _).comp
    ((h.limit_first.comp hz).sub (h.limit_second.comp hz))
  refine lift_limit hd he hu ((hz.eventually h.holds).mono fun _ h => h.2) ?_
  filter_upwards [hc,hr] with x hx hx'
  refine ⟨hx'.1,?_⟩
  rw [hx'.2]
  unfold terminalDirection
  simp only [← hx.1,← hx.2,quotient_phase,Complex.sub_im,Function.comp_apply]

end HeunSpectralTrees.Geometry

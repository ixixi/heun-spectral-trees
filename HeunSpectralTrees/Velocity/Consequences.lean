module

public import HeunSpectralTrees.Velocity.Cylinder

@[expose] public section

/-! # The integrated identity in its centered form -/

namespace HeunSpectralTrees.Velocity
open Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}

def centeredCross (V a : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ w in (0:ℝ)..1, (V t (2*π*w) - Phase.velocityMean (V t))*a t (2*π*w)

theorem center_cross (v : Trace x j l) (h : LogBand v.v) :
    cross v.v h.a = centeredCross v.v h.a := by
  funext t
  unfold cross centeredCross
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (crossInt h.hf (v.transport t).cont)
    ((angleInt h.hf t).const_mul _),intervalIntegral.integral_const_mul,angle_zero h.hf t,
    mul_zero,sub_zero]

theorem cylinder_energy {u : Transported v} (hn : ∀ t y, u.G t y ≠ 0)
    (h₀ : u.End atBot 1) {c : ℂ} (h : u.End atTop c) (hc : c ≠ 0) :
    ∃ d : LogBand v.v, d.D = -Real.log ‖c‖ ∧
      Integrable (energy d.a d.b) ∧ Integrable (centeredCross v.v d.a) ∧
      d.D = (∫ t, energy d.a d.b t) ∧ d.D = (∫ t, centeredCross v.v d.a t) ∧
      d.D ≤ C^2*(∫ t, logDensity x.mass.profile t) := by
  obtain ⟨d,_,hd,_⟩ := normalized_logBand hn h₀ h hc
  refine ⟨d,hd,?_⟩
  rw [← center_cross v d]
  exact integrated v d

theorem displacement_log {V : ℝ → ℝ → ℝ} {d : LogBand V} {t y : ℝ} {g : ℂ}
    (h : Complex.exp (-displacement d t y - (y:ℂ)*Complex.I) = g) :
    Complex.exp ((t:ℂ) + (y:ℂ)*Complex.I + displacement d t y) = Complex.exp t / g := by
  rw [← h,← Complex.exp_sub]
  congr 1
  ring

end
end HeunSpectralTrees.Velocity

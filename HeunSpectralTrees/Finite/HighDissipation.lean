module

public import HeunSpectralTrees.Finite.HighBand

@[expose] public section

/-! # The signed area decreases at twice the dissipation rate -/

namespace HeunSpectralTrees.Finite.High.Transported

open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l} (u : Transported v)

def A (t : ℝ) := Slice.signed (u.G t) (u.d t)

def E (t : ℝ) := Slice.energy (u.G t) (u.d t)

theorem area_formula (t : ℝ) :
    u.A t = ∫ w in (0:ℝ)..1, (u.d t (2*π*w)).re*(u.G t (2*π*w)).im -
      (u.d t (2*π*w)).im*(u.G t (2*π*w)).re := by
  have he := Complex.imCLM.intervalIntegral_comp_comm (u.area_int t)
  change (∫ w in (0:ℝ)..1, (conj (u.d t (2*π*w))*u.G t (2*π*w)).im) = u.A t at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro w _
  simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re]
  ring

theorem jacobian_formula (t : ℝ) :
    (∫ w in (0:ℝ)..1, (u.d t (2*π*w)).re*(evolve v u.G u.d t (2*π*w)).im -
      (evolve v u.G u.d t (2*π*w)).re*(u.d t (2*π*w)).im) = -u.E t := by
  change _ = -((∫ w in (0:ℝ)..1, ‖u.d t (2*π*w)‖^2)-u.A t)
  rw [neg_sub,u.area_formula,← intervalIntegral.integral_sub
    ((Velocity.productInt u.re u.im t).sub (Velocity.productInt u.im u.re t)) (u.speed_int t)]
  apply intervalIntegral.integral_congr
  intro w _
  simp [evolve,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem dA (t : ℝ) : HasDerivAt u.A (-2*u.E t) t := by
  have h := (Velocity.jacobian u.re u.im t).fun_sub (Velocity.jacobian u.im u.re t)
  convert h using 1
  · funext y
    rw [u.area_formula,intervalIntegral.integral_sub
      (Velocity.productInt u.re u.im y) (Velocity.productInt u.im u.re y)]
  · rw [← intervalIntegral.integral_sub (Velocity.jacobianInt u.re u.im t)
        (Velocity.jacobianInt u.im u.re t)]
    rw [show -2*u.E t = 2*(-u.E t) by ring,← u.jacobian_formula,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro w _
    dsimp
    ring

end
end HeunSpectralTrees.Finite.High.Transported

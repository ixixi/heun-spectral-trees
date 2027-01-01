module

public import HeunSpectralTrees.Velocity.Branch
public import HeunSpectralTrees.Velocity.Change
public import HeunSpectralTrees.Finite.HighEndpoints

@[expose] public section

/-! # Constancy of the winding after removing the first angular mode -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} (a : Branch u)

def unwound (u : Transported v) (t y : ℝ) := u.G t y / phaseFactor (-1) y

theorem wind_ne (y : ℝ) : phaseFactor (-1) y ≠ 0 := exp_ne_zero _

theorem disp_exp (t y : ℝ) : Complex.exp (-disp a t y) = unwound u t y := by
  unfold disp unwound phaseFactor
  rw [show -(-a.W t y - (y:ℂ)*I) = a.W t y - I*((-1:ℤ):ℂ)*(y:ℂ) by push_cast; ring,
    Complex.exp_sub,a.eq]

theorem unwound_periodic (u : Transported v) (t : ℝ) :
    Function.Periodic (unwound u t) (2*π) := by
  intro y
  unfold unwound
  rw [u.periodic]
  congr 1
  unfold phaseFactor
  rw [show I*((-1:ℤ):ℂ)*((y+2*π:ℝ):ℂ) = I*((-1:ℤ):ℂ)*(y:ℂ)-2*π*I by push_cast; ring,
    Complex.exp_periodic.sub_eq]

theorem unwound_dist (u : Transported v) (c : ℂ) (t y : ℝ) :
    ‖unwound u t y-c‖ = ‖u.G t y-c*phaseFactor (-1) y‖ := by
  unfold unwound
  rw [div_sub' (wind_ne _),mul_comm (phaseFactor (-1) _) c,norm_div,phaseFactor_norm,div_one]

theorem disp_periodic_of_eq {t : ℝ} (h : disp a t (2*π) = disp a t 0) (s : ℝ) :
    Function.Periodic (disp a s) (2*π) := by
  let f : ℝ × ℝ → ℂ := fun z => -disp a z.1 (z.2+2*π)
  let g : ℝ × ℝ → ℂ := fun z => -disp a z.1 z.2
  have hf : Continuous f :=
    ((disp_cont a).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).neg
  have hg : Continuous g := (disp_cont a).neg
  have he (z : ℝ × ℝ) (_ : z ∈ univ) : Complex.exp (f z) = Complex.exp (g z) := by
    unfold f g
    rw [disp_exp,disp_exp,unwound_periodic]
  intro y
  have hh := unique_log isPreconnected_univ hf.continuousOn hg.continuousOn he
    (mem_univ (s,y)) (mem_univ (t,0))
  unfold f g at hh
  simp only [zero_add,h,sub_self,sub_eq_zero,neg_inj] at hh
  exact hh

end
end HeunSpectralTrees.Velocity

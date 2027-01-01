module

public import HeunSpectralTrees.Finite.HighArcScale

@[expose] public section

/-! # The signed difference between two full seam integrals -/

namespace HeunSpectralTrees.Finite.High

open Real Set MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l i : Fin (k+1)} {v : Trace x j l}

namespace Transported

variable (u : Transported v)

def line (a : ℝ → ℝ) (t : ℝ) := (x.rate t:ℂ)*u.turnValue t (a t)
def lineIntegral (a : ℝ → ℝ) := ∫ t, u.line a t

theorem line_int {a : ℝ → ℝ} (ha : Continuous a) : Integrable (u.line a) := by
  have hr : Continuous (fun t => (x.rate t:ℂ)) := Complex.continuous_ofReal.comp x.raw_mass_cont
  have he : Continuous (u.line a) := hr.mul (u.continuous.comp (show
    Continuous (fun t : ℝ => (t,2*π*a t)) by fun_prop))
  refine (x.raw_mass_int.mul_const u.M).mono' he.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [line,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 < x.rate t from mul_pos (x.hp t) (x.raw_pos t)).le]
  exact mul_le_mul_of_nonneg_left (u.bounded t _) (mul_pos (x.hp t) (x.raw_pos t)).le

end Transported

namespace AxisArc

variable (a : AxisArc v i) (u : Transported v)

def fromSeam := u.lineIntegral (fun _ => a.a)
def toSeam := u.lineIntegral (fun t => a.a+a.w t)

theorem seam_eq : a.seam u = fun t => (a.sign:ℂ)*
    (u.line (fun s => a.a+a.w s) t-u.line (fun _ => a.a) t) := by
  funext t
  unfold seam Transported.jump Transported.line
  ring

theorem seam_int : Integrable (a.seam u) := by
  rw [a.seam_eq u]
  exact ((u.line_int (a := fun s => a.a+a.w s) (continuous_const.add a.w_cont)).sub
    (u.line_int (a := fun _ => a.a) continuous_const)).const_mul _

theorem seam_diff : (∫ t, a.seam u t) = (a.sign:ℂ)*(a.toSeam u-a.fromSeam u) := by
  rw [a.seam_eq u,integral_const_mul,integral_sub
    (u.line_int (a := fun s => a.a+a.w s) (continuous_const.add a.w_cont)) (u.line_int (a := fun _ => a.a) continuous_const)]
  rfl

theorem average_identity : ((x.m i/x.factor:ℝ):ℂ)*(∫ t, a.charge u t) =
    Complex.I*(k:ℂ)/(2*π)*((a.sign:ℂ)*(a.toSeam u-a.fromSeam u)) := by
  have hi := (a.charge_int u).const_mul ((x.m i/x.factor:ℝ):ℂ)
  have hj := (a.seam_int u).const_mul (Complex.I*(k:ℂ)/(2*π))
  have he := integral_of_hasDerivAt_of_tendsto (a.dedge u)
    (hi.sub hj) (a.edge_end u x.decay.1) (a.edge_end u x.decay.2.1)
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul, sub_self,
    sub_eq_zero, a.seam_diff u] at he
  exact he

end AxisArc
end
end HeunSpectralTrees.Finite.High

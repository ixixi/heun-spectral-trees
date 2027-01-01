module

public import HeunSpectralTrees.Finite.HighAxisArc
public import HeunSpectralTrees.Finite.HighMoving

@[expose] public section

/-! # Boundary factors arising in the change of arclength variable -/

namespace HeunSpectralTrees.Finite.High

open Real Set MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l i : Fin (k+1)} {v : Trace x j l}

namespace Sectors

variable (x : Sectors k)

def rate (t : ℝ) := x.p t*x.raw t
def boundaryFactor (i : Fin (k+1)) (t : ℝ) := x.ρ i t*exp (-t)

theorem boundaryFactor_le (i : Fin (k+1)) (t : ℝ) :
    x.boundaryFactor i t ≤ x.raw t :=
  mul_le_mul_of_nonneg_right ((div_lt_one (x.hs t)).mp (x.u_lt_one i t)).le (exp_pos _).le

theorem dboundary (i : Fin (k+1)) (t : ℝ) :
    HasDerivAt (x.boundaryFactor i) (x.rate t*x.A i t-x.boundaryFactor i t) t := by
  have hd : HasDerivAt (x.ρ i) (x.A i t*(x.s t*x.p t)) t := x.dρ i t
  convert hd.fun_mul (hasDerivAt_id' t).neg.exp using 1
  · rfl
  · simp only [boundaryFactor,rate,raw,Pi.neg_apply]
    ring

theorem rate_eq (i : Fin (k+1)) (t : ℝ) :
    x.rate t*x.A i t = x.m i/x.factor*x.weight i t := by
  change _ = x.m i/x.factor*(x.p t*(x.factor*x.raw t)*x.A i t/x.m i)
  have hm := x.m_pos i
  have hf := x.factor_pos
  unfold rate
  field_simp

end Sectors

namespace AxisArc

variable (a : AxisArc v i) (u : Transported v)

def edge (t : ℝ) := (x.boundaryFactor i t:ℂ)*u.averageAt a.w t

def charge (t : ℝ) := (x.weight i t:ℂ)*u.averageAt a.w t

def seam (t : ℝ) := (a.sign:ℂ)*(x.rate t:ℂ)*u.jump a.a a.w t

theorem scale (t : ℝ) : x.boundaryFactor i t = (k:ℝ)*a.w t*a.sign*x.rate t := by
  rw [mul_assoc (k:ℝ),a.width,Phase.width]
  unfold Sectors.rate Sectors.raw Sectors.boundaryFactor Sectors.u
  have hp := x.hp t
  have hs := x.hs t
  have hk := x.hkR
  field_simp

theorem dedge (t : ℝ) :
    HasDerivAt (a.edge u)
      (((x.m i/x.factor:ℝ):ℂ)*a.charge u t-
        Complex.I*(k:ℂ)/(2*π)*a.seam u t) t := by
  convert (x.dboundary i t).ofReal_comp.fun_mul (a.derivative u t) using 1
  · rfl
  rw [x.rate_eq,a.scale]
  unfold charge seam
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hw := Complex.ofReal_ne_zero.mpr (a.width_ne t)
  field_simp
  ring

theorem w_cont : Continuous a.w :=
  continuous_iff_continuousAt.mpr fun t => (a.dw t).continuousAt

theorem charge_int : Integrable (a.charge u) :=
  weighted_average_integrable x i a.w_cont u.continuous u.bounded

theorem edge_le (t : ℝ) : ‖a.edge u t‖ ≤ x.raw t*u.M := by
  rw [edge,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 < x.boundaryFactor i t from mul_pos (x.hρ i t) (exp_pos _)).le]
  refine mul_le_mul (x.boundaryFactor_le i t) ?_ (norm_nonneg _) (x.raw_pos t).le
  unfold Transported.averageAt Phase.angularMean
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := u.M)
    (f := fun y => u.G t (2*π*a.w t*y)) (fun _ _ => u.bounded _ _)

theorem edge_end {L : Filter ℝ} (h : Tendsto x.raw L (𝓝 0)) :
    Tendsto (a.edge u) L (𝓝 0) := by
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.mul_const u.M : Tendsto (fun t => x.raw t*u.M) L (𝓝 0))
      (fun _ => norm_nonneg _) (a.edge_le u))

end AxisArc
end
end HeunSpectralTrees.Finite.High

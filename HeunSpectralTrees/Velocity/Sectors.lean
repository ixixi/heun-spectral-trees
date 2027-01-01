module

public import HeunSpectralTrees.Velocity.Piecewise
public import HeunSpectralTrees.Finite.HighTrace

@[expose] public section

/-! # Ordered angular lengths, seam velocities and the vanishing total increment -/

namespace HeunSpectralTrees.Velocity

open Finite.High Real Set
noncomputable section

variable {k : ℕ} (x : Sectors k) (e : Equiv.Perm (Fin (k+1)))

def lengths (t : ℝ) (i : Fin (k+1)) := 2*π*Phase.width x (e i) t

def slopes (t : ℝ) (i : Fin (k+1)) := x.slope (e i) t

theorem lengths_pos (t : ℝ) (i : Fin (k+1)) : 0 < lengths x e t i :=
  mul_pos turn_pos (Phase.width_pos x (e i) t)

theorem lengths_sum (t : ℝ) : ∑ i, lengths x e t i = 2*π := by
  unfold lengths
  rw [← Finset.mul_sum,Equiv.sum_comp e (fun j => Phase.width x j t),x.widths_sum,mul_one]

theorem dlengths (t : ℝ) (i : Fin (k+1)) :
    HasDerivAt (fun s => lengths x e s i) (-(slopes x e t i*lengths x e t i)) t := by
  unfold slopes lengths
  convert (x.dwidth (e i) t).const_mul (2*π) using 1
  ring

theorem increments_sum (t : ℝ) : ∑ i, slopes x e t i*lengths x e t i = 0 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => dlengths x e t i)
  have he : (fun s => ∑ i, lengths x e s i) = fun _ => 2*π := funext (lengths_sum x e)
  rw [he,Finset.sum_neg_distrib] at hd
  exact neg_eq_zero.mp (hd.unique (hasDerivAt_const _ _))

theorem slopes_bounds (t : ℝ) (i : Fin (k+1)) :
    slopes x e t i ∈ Icc (-(x.p t-x.b t)) (x.b t) := x.slope_bounds (e i) t

def velocity (t : ℝ) := speed (lengths x e t) (slopes x e t)

theorem velocity_transport (t : ℝ) :
    Phase.Transport (velocity x e t) (x.b t) (x.p t-x.b t) :=
  transport (lengths_pos x e t) (lengths_sum x e t) (increments_sum x e t)
    (slopes_bounds x e t)

end
end HeunSpectralTrees.Velocity

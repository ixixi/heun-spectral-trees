module

public import HeunSpectralTrees.Velocity.Sectors
public import HeunSpectralTrees.Velocity.Edges
public import HeunSpectralTrees.Velocity.Bounds

@[expose] public section

/-! # The velocity trace for the seam preceding the first sector -/

namespace HeunSpectralTrees.Velocity

open Finite.High Real
noncomputable section

variable {k : ℕ} (x : Sectors k) (e : Equiv.Perm (Fin (k+1)))

def orderedTrace : Trace x (e 0) (e (Fin.last k)) where
  v := velocity x e
  transport := velocity_transport x e
  plus t _ hy := speed_first (lengths_pos x e t) (lengths_sum x e t) (increments_sum x e t) hy
  minus t y hy := by
    rw [mul_neg]
    exact speed_last (lengths_pos x e t) (lengths_sum x e t) (increments_sum x e t) hy

/-- Begin with the sector following l, in the positive cyclic order. -/
def order (l : Fin (k+1)) := Equiv.addLeft (l+1)

theorem order_first (l : Fin (k+1)) : order l 0 = l+1 := add_zero _

theorem order_last (l : Fin (k+1)) : order l (Fin.last k) = l := by
  change l+1+Fin.last k = l
  rw [add_assoc,add_comm 1,Fin.last_add_one,add_zero]

def trace (l : Fin (k+1)) : Trace x (l+1) l where
  v := velocity x (order l)
  transport := velocity_transport x (order l)
  plus t y hy := by simpa only [orderedTrace,order_first] using (orderedTrace x (order l)).plus t y hy
  minus t y hy := by simpa only [orderedTrace,order_last] using (orderedTrace x (order l)).minus t y hy

theorem velocity_bounds (l : Fin (k+1)) (t : ℝ) :
    (∀ θ, |velocity x (order l) t θ - Phase.velocityMean (velocity x (order l) t)| ≤
      π*(x.p t-x.b t)*(1-(x.mass.profile t).u)) ∧
    ((∫ w in (0:ℝ)..1, (velocity x (order l) t (2*π*w) -
      Phase.velocityMean (velocity x (order l) t))^2) ≤ (x.mass.profile t).sigma^2) :=
  bounds x (trace x l) t

end
end HeunSpectralTrees.Velocity

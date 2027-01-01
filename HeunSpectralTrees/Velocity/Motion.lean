module

public import HeunSpectralTrees.Velocity.Sectors

@[expose] public section

/-! # The motion of each point of a sector, at fixed local angle -/

namespace HeunSpectralTrees.Velocity

open Finite.High Real Set
noncomputable section

variable {k : ℕ} (x : Sectors k) (e : Equiv.Perm (Fin (k+1))) (i : Fin (k+1))

/-- Angle at fraction y of sector e(i), measured from the chosen seam. -/
def position (y t : ℝ) := cut (lengths x e t) i + lengths x e t i*y

theorem position_mem {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (t : ℝ) :
    position x e i y t ∈ Icc (cut (lengths x e t) i)
      (cut (lengths x e t) i+lengths x e t i) :=
  ⟨le_add_of_nonneg_right (mul_nonneg (lengths_pos x e t i).le hy.1),
    add_le_add_right (mul_le_of_le_one_right (lengths_pos x e t i).le hy.2) _⟩

theorem velocity_position {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (t : ℝ) :
    velocity x e t (position x e i y t) =
      cut (fun j => slopes x e t j*lengths x e t j) i + slopes x e t i*(lengths x e t i*y) := by
  have he := speed_at (lengths_pos x e t) (lengths_sum x e t) (increments_sum x e t)
    (position_mem x e i hy t)
  unfold position at he
  rw [add_sub_cancel_left] at he
  exact he

theorem dposition {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (position x e i y) (-velocity x e t (position x e i y t)) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.Iio i) (fun j _ => dlengths x e t j)
  rw [Finset.sum_neg_distrib] at hd
  rw [velocity_position x e i hy t]
  convert hd.fun_add ((dlengths x e t i).mul_const y) using 1
  · rfl
  unfold cut
  ring

/-- Local angle in radians has range [0, 2π/k]. -/
def theta (φ : ℝ) := position x e i ((k:ℝ)*φ/(2*π))

theorem dtheta {φ : ℝ} (hφ : φ ∈ Icc (0:ℝ) (2*π/(k:ℝ))) (t : ℝ) :
    HasDerivAt (theta x e i φ) (-velocity x e t (theta x e i φ t)) t := by
  have h : (k:ℝ)*φ/(2*π) ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg k) hφ.1) turn_pos.le,?_⟩
    rw [div_le_iff₀ turn_pos,one_mul,mul_comm]
    exact (le_div_iff₀ x.hkR).mp hφ.2
  exact dposition x e i h t

theorem theta_phi (φ t : ℝ) :
    HasDerivAt (fun y => theta x e i y t) (x.ρ (e i) t / (x.s t*x.p t)) φ := by
  have hd := (((((hasDerivAt_id' φ).const_mul (k:ℝ)).div_const (2*π)).const_mul
    (lengths x e t i)).const_add (cut (lengths x e t) i))
  have hk := x.hkR
  have hp := x.hp t
  have hs := x.hs t
  convert hd using 1
  · rfl
  unfold lengths Phase.width Sectors.u
  field_simp

end
end HeunSpectralTrees.Velocity

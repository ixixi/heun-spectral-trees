module

public import HeunSpectralTrees.LowRadial.AxisExtension
public import HeunSpectralTrees.Finite.PhysicalOrder
public import HeunSpectralTrees.Finite.LowTrace

@[expose] public section

/-! # Regular axes in cyclic order, with an arbitrary choice of common scale -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry HeunSpectralTrees.Finite HeunSpectralTrees.Finite.High.Strip LowContact.Hull LowContact.Motion
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    {d : Cycle Γ}

theorem polynomial_tips (h : Fan X Γ) (ht : ∀ i, d.tips i ∈ range X) :
    rootPolynomial d.tips = rootPolynomial X := by
  choose f hf using ht
  have hh : Function.Injective f := fun i j e =>
    d.distinct h ((hf i).symm.trans ((congrArg X e).trans (hf j)))
  let σ := Equiv.ofBijective f (_root_.Finite.injective_iff_bijective.mp hh)
  have he : d.tips = X ∘ σ := funext (fun i => (hf i).symm)
  rw [he]
  exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (X i))

theorem phase_turns (hk : 0 < k) (j : ℕ) : Low.phase k (2*(j:ℤ)) ^ k = 1 := by
  rw [Low.phase_power,show (k:ℤ) * (2*j) = j*((k:ℤ)+k) by ring,
    ← Low.phase_power,Low.phase_add,Low.phase_pi hk,neg_one_mul,neg_neg,one_pow]

structure PhysicalEquation (X : Fin (k+1) → ℂ) (d : Cycle Γ) : Prop where
  tips : ∀ i, d.tips i ∈ range X
  regular : ∀ i, ∀ z ∈ H k (radii Γ i),
    (d i).A z * deriv (d i).A z ^ k = (rootPolynomial X).eval ((d i).A z)

theorem physical_axis (h : Fan X Γ) (hd : PhysicalEquation X d) (i : Fin (k+1)) :
    RegularAxis d.tips (d.axis i) (sectorTip k (widths Γ i)) := by
  refine regular_edge (sector_angle h.order (h.widths_pos i)).ne'
    (sector_shape h.order (h.widths_pos i)) ((d i).zero (h.adjacent i)).1
    (d i).first.inj (d i).first.edge ?_
  rw [polynomial_tips h hd.tips]
  exact hd.regular i

def commonRotation (k : ℕ) (r : ℝ) : ℂ :=
  (r:ℂ)*Complex.exp ((↑(Real.pi/k:ℝ):ℂ)*Complex.I)

def flatWeight (k : ℕ) (j : Fin (k+1)) (r a : ℝ) : ℂ :=
  commonRotation k r * Low.phase k (2*(j.val:ℤ)) * (a:ℂ)

theorem rotated_axis (h : Fan X Γ) (hd : PhysicalEquation X d)
    (i : Fin (k+1)) {r a : ℝ} (he : lengths Γ i = r * a) :
    RegularAxis (fun j => d.tips j / d.tips 0) (fun s => d.axis i s / d.tips 0)
      (flatWeight k i r a) := by
  have h' := (physical_axis h hd i).scale (inv_ne_zero (d.nonzero h 0))
  have h'' : RegularAxis (fun j => d.tips j / d.tips 0) (fun s => d.axis i s / d.tips 0)
      (sectorTip k (widths Γ i)) := by simpa only [div_eq_inv_mul] using h'
  apply h''.rephase
  unfold flatWeight commonRotation sectorTip
  unfold lengths at he
  rw [he,Complex.ofReal_mul,mul_pow,mul_pow,phase_turns h.pos,mul_one]
  simp only [← mul_pow]
  congr 1
  ring

end
end HeunSpectralTrees.LowRadial

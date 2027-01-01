module

public import HeunSpectralTrees.Finite.HighCharts
public import HeunSpectralTrees.Velocity.Motion
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! # From the Cauchy–Riemann equations to transport on a moving sector -/

namespace HeunSpectralTrees.Finite.High

open Real Set Velocity

noncomputable section

variable {k : ℕ} {x : Sectors k}

theorem derivative_moving {G : ℝ → ℝ → ℂ} {t y v : ℝ} {θ : ℝ → ℝ}
    (hθ : HasDerivAt θ (-v) t) (hy : θ t = y)
    (hG : DifferentiableAt ℝ (Function.uncurry G) (t,y)) {c : ℂ}
    (hc : HasDerivAt (fun s => G s (θ s)) (G t y+c) t)
    (hd : HasDerivAt (G t) (Complex.I*c) y) :
    HasDerivAt (fun s => G s y)
      (G t y+((v:ℂ)-Complex.I)*(Complex.I*c)) t := by
  subst y
  let A := fderiv ℝ (Function.uncurry G) (t,θ t)
  have ha : HasFDerivAt (Function.uncurry G) A (t,θ t) := hG.hasFDerivAt
  have ha₁ : A (1,-v) = G t (θ t)+c :=
    (ha.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk hθ) rfl).unique hc
  have ha₂ : A (0,1) = Complex.I*c :=
    (ha.comp_hasDerivAt_of_eq (θ t) ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)) rfl).unique hd
  have ha₃ : A (1,0) = G t (θ t)+((v:ℂ)-Complex.I)*(Complex.I*c) := by
    have hp : ((1,0):ℝ × ℝ) = (1,-v)+v • ((0,1):ℝ × ℝ) := by ext <;> simp
    rw [hp,map_add,map_smul,ha₁,ha₂,Complex.real_smul]
    linear_combination c*Complex.I_sq
  rw [← ha₃]
  exact ha.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ (θ t))) rfl

theorem sector_transport (x : Sectors k) (e : Equiv.Perm (Fin (k+1))) (i : Fin (k+1))
    {G : ℝ → ℝ → ℂ} {t φ y : ℝ} (hφ : φ ∈ Ioo (0:ℝ) (2*π/k))
    (hy : theta x e i φ t = y)
    (hG : DifferentiableAt ℝ (Function.uncurry G) (t,y)) {c : ℂ}
    (ht : HasDerivAt (fun s => G s (theta x e i φ s)) (G t y+c) t)
    (ha : HasDerivAt (fun a => G t (theta x e i a t))
      (Complex.I*c*↑(x.ρ (e i) t / (x.s t*x.p t))) φ) :
    HasDerivAt (G t) (Complex.I*c) y ∧
    HasDerivAt (fun s => G s y)
      (G t y+((velocity x e t y:ℂ)-Complex.I)*(Complex.I*c)) t := by
  subst y
  have ht' := dtheta x e i (Ioo_subset_Icc_self hφ) t
  have ha' := theta_phi x e i φ t
  have hg : DifferentiableAt ℝ (G t) (theta x e i φ t) :=
    (hG.hasFDerivAt.comp_hasDerivAt_of_eq (theta x e i φ t)
      ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)) rfl).differentiableAt
  have he := (hg.hasDerivAt.scomp φ ha').unique ha
  rw [Complex.real_smul,mul_comm] at he
  have hp := Complex.ofReal_ne_zero.mpr
    (div_pos (x.hρ (e i) t) (mul_pos (x.hs t) (x.hp t))).ne'
  have hd : HasDerivAt (G t) (Complex.I*c) (theta x e i φ t) := by
    rw [← mul_right_cancel₀ hp he]
    exact hg.hasDerivAt
  exact ⟨hd,derivative_moving ht' rfl hG ht hd⟩

end
end HeunSpectralTrees.Finite.High

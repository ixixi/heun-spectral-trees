module

public import HeunSpectralTrees.LowRadial.Monomial

@[expose] public section

/-! # Variation at a fixed base point and cancellation of the poles -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {z : ℂ}

def rho (X v : Fin (k+1) → ℂ) (z y : ℂ) :=
  (k:ℂ)⁻¹ * y * ∑ j, v j / (z-X j)

def rootVariation (X v : Fin (k+1) → ℂ) (z y u : ℂ) :=
  y * ∏ j, (1+u*(-(v j / (z-X j)))) ^ (-((k:ℂ)⁻¹))

theorem root_value (X v : Fin (k+1) → ℂ) (z y : ℂ) : rootVariation X v z y 0 = y := by
  simp [rootVariation]

theorem root_equation (hk : 0 < k) (v : Fin (k+1) → ℂ) (y : ℂ)
    (hx : ∀ j, z ≠ X j) (hy : y^k = z / ∏ j, (z-X j)) (u : ℂ) :
    (rootVariation X v z y u)^k = z / ∏ j, (z-(X j+u*v j)) := by
  have hf (j) : z-(X j+u*v j) = (z-X j)*(1+u*(-(v j / (z-X j)))) := by
    have h := sub_ne_zero.mpr (hx j)
    field_simp
    ring
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [rootVariation,mul_pow,hy,← Finset.prod_pow]
  simp_rw [hf,Finset.prod_mul_distrib,← cpow_nat_mul,mul_neg,mul_inv_cancel₀ h,
    cpow_neg,cpow_one,Finset.prod_inv_distrib,div_eq_mul_inv,mul_inv_rev]
  ring

theorem rho_deriv (X v : Fin (k+1) → ℂ) (z y : ℂ) :
    HasDerivAt (rootVariation X v z y) (rho X v z y) 0 := by
  have hd (j) := deriv_power_step (-((k:ℂ)⁻¹)) (-(v j / (z-X j)))
  have hp := (HasDerivAt.fun_finsetProd (u := Finset.univ) fun j _ => hd j).const_mul y
  unfold rootVariation
  simpa [rho,← Finset.mul_sum,mul_left_comm,mul_assoc] using! hp

theorem regularized (X : Fin (k+1) → ℂ) (n : ℕ) (y : ℂ)
    (hz : z ≠ 0) (hx : ∀ j, z ≠ X j) :
    y * modeDensity X n z = rho X (fun j => X j^(n+1)) z y +
      y * (((n:ℂ)+1) * z^n + z^(n+1) * (k:ℂ)⁻¹ * (z⁻¹-∑ j, (z-X j)⁻¹)) := by
  have he (j) : -((k:ℂ)⁻¹) * powerChord n (X j) z =
      (k:ℂ)⁻¹ * (X j^(n+1)/(z-X j)) - z^(n+1) * (k:ℂ)⁻¹ * (z-X j)⁻¹ := by
    have hd : powerChord n (X j) z = (z^(n+1)-X j^(n+1))/(z-X j) := by
      rw [eq_div_iff (sub_ne_zero.mpr (hx j)),powerChord]
      simpa using geom_sum₂_mul z (X j) (n+1)
    rw [hd,div_eq_mul_inv,div_eq_mul_inv]
    ring
  unfold modeDensity rho
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  have h : z^(n+1) * z⁻¹ = z^n := by rw [pow_succ,mul_assoc,mul_inv_cancel₀ hz,mul_one]
  rw [mul_sub,show z^(n+1)*(k:ℂ)⁻¹*z⁻¹ = z^n*(k:ℂ)⁻¹ by rw [mul_right_comm,h]]
  ring

end
end HeunSpectralTrees.LowRadial

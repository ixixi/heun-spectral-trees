module

public import HeunSpectralTrees.LowRadial.Slit
public import HeunSpectralTrees.LowRadial.Parameter
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

/-! # Holomorphic dependence of the strict radial periods -/

namespace HeunSpectralTrees.LowRadial
open HeunSpectralTrees.Finite.Low Complex MeasureTheory Set
noncomputable section

variable {k : ℕ}

def density (k : ℕ) (t : ℝ) : ℂ :=
  (t:ℂ)^((k:ℂ)⁻¹-1) * (1-(t:ℂ))^(-((k:ℂ)⁻¹))

theorem real_density {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    density k t = ↑(t^((k:ℝ)⁻¹-1) * (1-t)^(-((k:ℝ)⁻¹))) := by
  rw [ofReal_mul,ofReal_cpow ht.1,ofReal_cpow (sub_nonneg.mpr ht.2)]
  simp only [density,ofReal_sub,ofReal_neg,ofReal_inv,ofReal_one,ofReal_natCast]

theorem integrable_density (hk : 1 < k) : IntegrableOn (density k) (Ioo 0 1) := by
  have ha : 1 < (k:ℝ) := by exact_mod_cast hk
  have he : (k:ℂ)⁻¹ = ↑((k:ℝ)⁻¹) := by simp
  have h := betaIntegral_convergent (u := (k:ℂ)⁻¹) (v := 1-(k:ℂ)⁻¹)
    (by rw [he,ofReal_re]; positivity)
    (by rw [he,sub_re,one_re,ofReal_re]; exact sub_pos.mpr (inv_lt_one_of_one_lt₀ ha))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  rw [show 1-(k:ℂ)⁻¹-1 = -((k:ℂ)⁻¹) by ring] at h
  exact h

def radialFactor (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  phase k (-(2*(i.val:ℤ))) * exp (Q i / (k:ℂ))

def strictPeriods (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : ℂ :=
  radialFactor Q i * ∫ t in Ioo (0:ℝ) 1, density k t * regularPart i (Q,(t:ℂ))

theorem smooth_strict (hk : 1 < k) : SmoothPeriods (k := k) strictPeriods := by
  intro i
  have hp : Differentiable ℂ (fun Q : Fin (k+1) → ℂ => radialFactor Q i) := by
    unfold radialFactor
    fun_prop
  exact hp.differentiableOn.mul (integral_weighted (G := regularPart i) (tube_open k)
    (fun _ hQ _ ht => regular_analytic i hQ ht.1) (integrable_density hk))

end
end HeunSpectralTrees.LowRadial

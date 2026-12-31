module

public import HeunSpectralTrees.Geometry.Phase
public import HeunSpectralTrees.Geometry.InnerDevelop
public import HeunSpectralTrees.Geometry.DefectLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed power coordinates and the two sides of the cut -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real
variable {k m : ℕ} {R θ : ℝ}

theorem norm_polar (hR : 0 < R) (θ : ℝ) : ‖(R:ℂ)*phase θ‖ = R := by
  rw [norm_mul,phase_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]

theorem log_polar (hR : 0 < R) (hθ : θ ∈ Ioo (-π) π) :
    Complex.log ((R:ℂ)*phase θ) = (Real.log R:ℂ) + (θ:ℂ)*Complex.I := by
  have he : (R:ℂ)*phase θ = Complex.exp ((Real.log R:ℂ) + (θ:ℂ)*Complex.I) := by
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hR,phase]
  rw [he]
  exact Complex.log_exp (by simpa using hθ.1) (by simpa using hθ.2.le)

theorem cpow_polar (hR : 0 < R) (hθ : θ ∈ Ioo (-π) π) (a : ℝ) :
    ((R:ℂ)*phase θ)^(a:ℂ) = ↑(R^a : ℝ)*phase (a*θ) := by
  have hn : (R:ℂ)*phase θ ≠ 0 := norm_pos_iff.mp (by rwa [norm_polar hR])
  rw [Complex.cpow_def_of_ne_zero hn,log_polar hR hθ,Real.rpow_def_of_pos hR,
    Complex.ofReal_exp,Complex.ofReal_mul,phase,Complex.ofReal_mul,← Complex.exp_add]
  congr 1
  ring

theorem nonreal_polar (hR : 0 < R) (hθ : θ ∈ Ioo (-π) π) (hne : θ ≠ 0) :
    ((R:ℂ)*phase θ).im ≠ 0 := by
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,phase,
    Complex.exp_ofReal_mul_I_im]
  refine mul_ne_zero hR.ne' ?_
  rcases hne.lt_or_gt with ht | ht
  · have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht) (neg_lt.mp hθ.1)
    rw [Real.sin_neg] at h
    exact (neg_pos.mp h).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi ht hθ.2).ne'

theorem extend_signed {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ θ ∈ Ioo (-π) π, θ ≠ 0 → A θ = B θ) (hθ : θ ∈ Icc (-π) π) :
    A θ = B θ := by
  refine closure_minimal (s := Ioo (-π) 0 ∪ Ioo 0 π) ?_ (isClosed_eq hA hB) ?_
  · rintro t (ht|ht)
    · exact h _ ⟨ht.1,ht.2.trans Real.pi_pos⟩ ht.2.ne
    · exact h _ ⟨(neg_neg_of_pos Real.pi_pos).trans ht.1,ht.2⟩ ht.1.ne'
  · rw [closure_union,closure_Ioo (neg_ne_zero.mpr Real.pi_pos.ne'),closure_Ioo Real.pi_pos.ne]
    rcases le_total θ 0 with h₁|h₁
    · exact Or.inl ⟨hθ.1,h₁⟩
    · exact Or.inr ⟨h₁,hθ.2⟩

theorem inner_polar_continuous (hk : 0 < k) (hm : m < k) (R : ℝ) :
    Continuous (fun θ => innerDistance k m 1 ((R:ℂ)*phase θ)) :=
  (plane_continuous_distanceTo hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm) 1).comp
    (continuous_const.prodMk (continuous_const.mul continuous_phase))

end HeunSpectralTrees.Geometry

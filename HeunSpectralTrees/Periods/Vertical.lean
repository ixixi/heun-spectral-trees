module

public import HeunSpectralTrees.Periods.RotateRay
public import HeunSpectralTrees.Periods.Arm
public import HeunSpectralTrees.Periods.Jump
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The vertical arm in the rotated quartic example -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial Complex Filter Set
open scoped Topology

theorem quartic_rotation : ((X : ℂ[X])^4-X).scaleRoots I = X^4 + C I*X := by
  have hd : ((X : ℂ[X])^4-X).natDegree = 4 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  apply Polynomial.funext
  intro z
  obtain ⟨w,rfl⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp (isUnit_iff_ne_zero.mpr I_ne_zero)).2 z
  rw [scaleRoots_eval_mul,hd]
  simp only [eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C,mul_pow,
    show I^4 = 1 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,I_sq]; norm_num]
  rw [← mul_assoc,I_mul_I]
  ring

theorem vertical_arm (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    I*x ∈ spectralTree 3 (X^4 + C I*X) := by
  have hd : ((X : ℂ[X])^4-X).natDegree = 3+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  have hm : ((X : ℂ[X])^4-X).Monic :=
    (monic_X_pow 4).sub_of_left (by simp)
  rw [← quartic_rotation,rotation_tree hd norm_I]
  refine ⟨x,star_subset_tree (by decide) rfl hd hm ?_,rfl⟩
  refine ⟨1,one_pow _,?_⟩
  rw [segment_eq_image]
  exact ⟨x,hx,by simp [Complex.real_smul]⟩

theorem vertical_jump {A : ℂ → ℂ} {γ : ℝ → ℂ} {P : ℂ}
    (hd : HasDerivAt A (-(3 : ℂ)⁻¹ * P) (γ 0)) (hγ : HasDerivAt γ I 0) (hn : P ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), (A (γ s)).re = 0)
    (hl : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), (A (γ 0 + (s : ℂ) * (I * I))).re ≤ 0) :
    P.im = 0 ∧ P.re ≠ 0 := by
  have ht := (action_tangent hd hγ norm_I he hl).1
  have e := mul_right_cancel₀ I_ne_zero ht
  have hr : P = -3 * ((‖-(3:ℂ)⁻¹ * P‖ : ℝ) : ℂ) := by
    rw [← e]
    field_simp
  have hi : P.im = 0 := by rw [hr]; simp
  exact ⟨hi,fun h => hn (Complex.ext h hi)⟩

end HeunSpectralTrees.Periods

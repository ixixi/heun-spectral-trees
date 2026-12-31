module

public import HeunSpectralTrees.Periods.StarHull
public import HeunSpectralTrees.Periods.RotateRay
public import HeunSpectralTrees.Geometry.TipCount

/-! # The number of rays at the central leading root -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial

variable {k : ℕ} {Q : ℂ[X]}

theorem star_scaleRoots (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q = X^(k+1)-X) {ζ : ℂ} (hζ : ζ^k = 1) :
    Q.scaleRoots ζ = Q := by
  have hne : ζ ≠ 0 := norm_ne_zero_iff.mp
    ((Complex.norm_eq_one_of_pow_eq_one hζ hk.ne').symm ▸ one_ne_zero)
  apply Polynomial.funext
  intro z
  obtain ⟨w,rfl⟩ :=
    (IsUnit.isUnit_iff_mulLeft_bijective.mp (isUnit_iff_ne_zero.mpr hne)).2 z
  rw [scaleRoots_eval_mul,hd,arm_eval hQ,arm_eval hQ,pow_succ,hζ,one_mul,mul_pow,hζ,one_mul]
  ring

theorem star_central_count (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (hQ : Q = X^(k+1)-X) (hm : Q.Monic) :
    Nat.card {γ // IsShortestRay k Q 0 γ} = k := by
  have hk' : 0 < k := by omega
  have hm' := arm_multiplicity hk hQ hm
  obtain ⟨⟨γ,hγ⟩,hf,hu⟩ := all_shortestRay_count hk' hd hm hm' 0
  have h₀ := (rootMultiplicity_pos hm.ne_zero).mpr
    (show Q.IsRoot 0 by rw [Polynomial.IsRoot.def,arm_eval hQ]; simp)
  apply le_antisymm (by omega)
  let f : (rootDirections k) → {δ // IsShortestRay k Q 0 δ} :=
    fun ζ => ⟨fun s => ζ.val*γ s, by
      have hζ := (direction_mem hk' _).mp ζ.property
      have h := rotation_ray hd (Complex.norm_eq_one_of_pow_eq_one hζ hk'.ne') hγ
      rwa [star_scaleRoots hk' hd hQ hζ,mul_zero] at h⟩
  have hi : Function.Injective f := by
    intro ζ η he
    exact Subtype.ext (mul_right_cancel₀ (hγ.regular hk' hd hm' zero_lt_one).1
      (congrFun (congrArg Subtype.val he) 1))
  have hl := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_eq_fintype_card,Fintype.card_coe,direction_card hk'] at hl

end HeunSpectralTrees.Periods

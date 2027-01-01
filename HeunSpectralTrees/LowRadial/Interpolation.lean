module

public import HeunSpectralTrees.LowRadial.FixedMotion

@[expose] public section

/-! # The interpolation identity for all monomial variations -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {A : ℝ → Fin (k+1) → Arm}

theorem interpolate_modes (hs : StarTransport X A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Function.Injective (X t)) (hn : ∀ j, X t j ≠ 0)
    (L : (Fin (k+1) → ℂ) →L[ℂ] ℂ)
    (hL : ∀ v, L (fderiv ℂ (periodMap (X t) (A t) k) 0 v) = 0) (n : ℕ) :
    L (fun j => (A t j).eval (modeDensity (X t) n)) = 0 := by
  let i : Fin (k+n+1) := ⟨n,by omega⟩
  let J (r : Fin (k+1)) : Fin (k+n+1) := ⟨r.val,by omega⟩
  let Y := fun j => X t j ^ (n+1)
  let b := (motion_chart hi hn).symm Y
  let w := ∑ r, b r • unitMode (J r)
  have hw : shift (X t) (k+n) w = Y := by
    simp only [w,map_sum,map_smul,shift_mode]
    ext j
    have he : displacement (X t) b j = Y j :=
      congrFun ((motion_chart hi hn).apply_symm_apply Y) j
    rw [← he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,J,displacement,LinearMap.coe_mk,
      AddHom.coe_mk,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    rw [pow_succ]
    ring
  have hz := shift_fixed hs ht (unitMode i - w) (by rw [map_sub,shift_mode,hw]; exact sub_self Y)
  have hh (r : Fin (k+1)) : L (fun j => (A t j).eval (modeDensity (X t) r.val)) = 0 := by
    rw [← period_mode (X t) (A t) r]
    exact hL _
  rw [map_sub,sub_eq_zero,period_mode] at hz
  change L (fun j => (A t j).eval (modeDensity (X t) i.val)) = 0
  rw [hz]
  simp only [w,map_sum,map_smul,period_mode,J,hh,smul_zero,Finset.sum_const_zero]

end
end HeunSpectralTrees.LowRadial

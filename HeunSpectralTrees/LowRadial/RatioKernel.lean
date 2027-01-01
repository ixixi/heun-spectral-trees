module

public import HeunSpectralTrees.LowRadial.Rigidity

@[expose] public section

/-! # The differential of the period ratios in tip coordinates -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ} {x : Fin (k+1) → ℂ} {a : Fin (k+1) → Arm}

def projective (x : Fin (k+1) → ℂ) (a : Fin (k+1) → Arm) (c : Fin (k+1) → ℂ) :=
  (periodMap x a k c 0)⁻¹ • periodMap x a k c

theorem projective_slope (x : Fin (k+1) → ℂ) (h0 : (a 0).moment 0 ≠ 0)
    (c : Fin (k+1) → ℂ) (h : fderiv ℂ (projective x a) 0 c = 0) :
    ∃ b : ℂ, fderiv ℂ (periodMap x a k) 0 c =
        b • (fun j => (a j).moment 0) := by
  let D := fun u => periodMap x a k u 0
  have hd : DifferentiableAt ℂ D 0 :=
    (contDiffAt_pi.mp (period_c1 x a k) 0).differentiableAt_one
  have hn : D 0 ≠ 0 := by simpa [D,period_zero] using h0
  have hr : DifferentiableAt ℂ (projective x a) 0 :=
    (hd.inv hn).smul (period_c1 x a k).differentiableAt_one
  have he : periodMap x a k =ᶠ[𝓝 0] D • projective x a := by
    filter_upwards [hd.continuousAt.eventually_ne hn] with u hu
    change periodMap x a k u = D u • ((D u)⁻¹ • periodMap x a k u)
    rw [smul_smul,mul_inv_cancel₀ hu,one_smul]
  refine ⟨fderiv ℂ D 0 c * ((a 0).moment 0)⁻¹,?_⟩
  rw [he.fderiv_eq,fderiv_smul hd hr,add_apply,
    smul_apply,h,smul_zero,zero_add,ContinuousLinearMap.smulRight_apply,
    projective,period_zero,smul_smul]

namespace StarPath

variable (p : StarPath k) {t : ℝ}

theorem kernel (ht : t ∈ Icc (0:ℝ) 1) (h0 : (p.arms t 0).moment 0 ≠ 0)
    (v : Fin (k+1) → ℂ) (hv : v 0 = 0)
    (h : fderiv ℂ (projective (p.X t) (p.arms t)) 0
      ((motion_chart (p.distinct t ht) (p.nonzero t ht)).symm v) = 0) : v = 0 := by
  obtain ⟨b,hb⟩ := projective_slope (p.X t) h0 _ h
  exact p.anchored ht v hv (p.rigidity ht h0 v b hb).2

end StarPath
end
end HeunSpectralTrees.LowRadial

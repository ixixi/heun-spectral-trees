module

public import HeunSpectralTrees.LowRadial.StarRank

@[expose] public section

/-! # From an infinitesimal period relation to a common scaling -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ} {x : Fin (k+1) → ℂ} {a : Fin (k+1) → Arm}

theorem coordinates_scale (hk : 0 < k) (x : Fin (k+1) → ℂ)
    (h0 : (a 0).moment 0 ≠ 0) :
    fderiv ℂ (coordinates x a) 0 (unitMode 0) =
      ((a 0).moment 0)⁻¹ • (fun j => (a j).moment 0) := by
  rw [coordinates_deriv x h0,scale_stationary hk,smul_zero,zero_add,gauge_scale hk x h0]

namespace StarPath

variable (p : StarPath k) {t : ℝ}

theorem only_scaling (ht : t ∈ Icc (0:ℝ) 1) (h0 : (p.arms t 0).moment 0 ≠ 0)
    {c : Fin (k+1) → ℂ} {b : ℂ}
    (h : fderiv ℂ (periodMap (p.X t) (p.arms t) k) 0 c =
      b • (fun j => (p.arms t j).moment 0)) :
    ∃ r : ℂ, c = r • unitMode 0 := by
  let w := (p.arms t 0).moment 0
  let h' := fderiv ℂ (gauge (p.X t) (p.arms t)) 0 c
  refine ⟨(w⁻¹*b+h')*w,p.coordinate_rank ht h0 ?_⟩
  rw [map_smul,coordinates_scale p.positive _ h0,coordinates_deriv _ h0,h,
    smul_smul,← add_smul,smul_smul,mul_assoc,mul_inv_cancel₀ h0,mul_one]

theorem rigidity (ht : t ∈ Icc (0:ℝ) 1) (h0 : (p.arms t 0).moment 0 ≠ 0)
    (v : Fin (k+1) → ℂ) (b : ℂ)
    (h : fderiv ℂ (periodMap (p.X t) (p.arms t) k) 0
      ((motion_chart (p.distinct t ht) (p.nonzero t ht)).symm v) =
        b • (fun j => (p.arms t j).moment 0)) :
    b = 0 ∧ ∃ r : ℂ, v = r • p.X t := by
  obtain ⟨r,hr⟩ := p.only_scaling ht h0 h
  constructor
  · rw [hr,map_smul,scale_stationary p.positive,smul_zero] at h
    exact (mul_eq_zero.mp (congrFun h.symm 0)).resolve_right h0
  · let T := motion_chart (p.distinct t ht) (p.nonzero t ht)
    refine ⟨r,?_⟩
    rw [← T.apply_symm_apply v,hr,map_smul]
    change r • displacement (p.X t) (unitMode 0) = _
    simp [displacement,unitMode,Pi.single_apply]

theorem anchored (ht : t ∈ Icc (0:ℝ) 1) (v : Fin (k+1) → ℂ) (h0 : v 0 = 0)
    (h : ∃ r : ℂ, v = r • p.X t) : v = 0 := by
  obtain ⟨r,rfl⟩ := h
  rw [Pi.smul_apply,smul_eq_mul,p.normalized t ht,mul_one] at h0
  rw [h0,zero_smul]

end StarPath
end
end HeunSpectralTrees.LowRadial

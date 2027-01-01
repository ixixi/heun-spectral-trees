module

public import HeunSpectralTrees.Phase.Masses
public import HeunSpectralTrees.Finite.HighProfiles

@[expose] public section

/-! The inhomogeneous bound at a level of the high-order profile. -/

namespace HeunSpectralTrees.Phase
open HeunSpectralTrees.Finite.High

theorem profile_V {k : ℕ} (x : Profile k) (i : Fin 6) (hi : (constants i).HasOrder k)
    {r s ua ub : ℝ} (hr : r ∈ Set.Icc 0 x.R) (hs : s ∈ Set.Icc 0 x.R)
    (ha : ua ∈ Set.Icc (0:ℝ) 1) (hb : ub ∈ Set.Icc (0:ℝ) 1) :
    ‖(r:ℂ) * angularMean (ua/(k*x.p)) (fun θ => Complex.exp (-Complex.I*θ)) -
      (s:ℂ) * angularMean (-(ub/(k*x.p))) (fun θ => Complex.exp (-Complex.I*θ))‖ ≤
      x.R * (x.datum i hi).V := by
  have hkp : 0 < (k:ℝ)*x.p :=
    mul_pos (by exact_mod_cast (show 0 < k by have := x.hk; omega)) x.hp
  apply inhomogeneous (P := (k:ℝ)*x.p) hr hs
    (div_nonneg ha.1 hkp.le) (div_nonneg hb.1 hkp.le)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [ha.2,hb.2]) hkp.le

end HeunSpectralTrees.Phase

module
public import HeunSpectralTrees.LowContact.Triangle
public import HeunSpectralTrees.LowContact.Unequal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Pullback along a boundary ray containing two tips -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set

variable {P : ℂ} {r θ : ℝ}

theorem ray_ratio (hp : Phase P θ) (r : ℝ) :
    r*turn θ/P = (↑(r/‖P‖):ℂ) := by
  rw [Complex.ofReal_div,show P=(‖P‖:ℂ)*turn θ from hp.2]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),norm_turn,mul_one,
    mul_div_mul_right _ _ (turn_ne θ)]

theorem ray_slit (hp : Phase P θ) (hr : r < ‖P‖) :
    1-r*turn θ/P ∈ Complex.slitPlane := by
  rw [ray_ratio hp]
  exact Or.inl (by simpa using sub_pos.mpr ((div_lt_one (norm_pos_iff.mpr hp.1)).mpr hr))

theorem ray_pole (hp : Phase P θ) (hr : r < ‖P‖) :
    pole P (r*turn θ) = (↑((1-r/‖P‖)^(-((4:ℝ)⁻¹))):ℂ) := by
  have hn := sub_pos.mpr ((div_lt_one (norm_pos_iff.mpr hp.1)).mpr hr)
  rw [pole,ray_ratio hp,Complex.ofReal_cpow hn.le,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_ofNat]

theorem ray_fourth (h₁ : -1 < θ) (h₂ : θ ≤ 1) (hr : 0 < r) :
    fourth (r*turn θ) = (↑(r^((4:ℝ)⁻¹)):ℂ)*turn (θ/4) := by
  have hp := phase_real_mul (a := θ) hr
  have ht := liftPow_cpow hp.1 (hp.arg_eq h₁ h₂) ((4:ℝ)⁻¹)
  rw [Complex.ofReal_inv,Complex.ofReal_ofNat] at ht
  rw [fourth,← ht,liftPow,norm_mul,norm_turn,mul_one,Complex.norm_real,
    Real.norm_of_nonneg hr.le,Complex.exp_add,← Complex.ofReal_mul,← Complex.ofReal_exp,
    Real.rpow_def_of_pos hr,turn,div_eq_mul_inv]

theorem ray_slanted (θ r : ℝ) (P : ℂ) :
    pole P (r*turn θ) = slanted θ P r := by
  rw [pole,slanted,kernel,div_div_eq_mul_div,Complex.ofReal_ofNat]

namespace Sector
variable (s : Sector)

theorem ray_B (hx : s.x=s.d) : Phase s.B (-s.x) := by rw [hx];exact s.hb

theorem X_in_cone (hd : 0 < s.d) (hx : s.x=s.d) : s.X ∈ s.cone := by
  refine ⟨(s.hx.im_neg (by linarith [s.x_le]) (by linarith)).le,?_⟩
  rw [s.hx.ratio (s.ray_B hx)]
  simp

theorem open_X {t : ℝ} :
    side 0 s.X t = (↑(‖s.X‖*t):ℂ)*turn (-s.x) := by
  rw [side,sub_zero,zero_add,Complex.ofReal_mul,mul_comm (‖s.X‖:ℂ),mul_assoc,← s.hx.2]

theorem beyond_X {t : ℝ} (hx : s.x=s.d) :
    side s.X s.B t = (↑(‖s.X‖+(‖s.B‖-‖s.X‖)*t):ℂ)*turn (-s.x) := by
  have h := s.ray_B hx
  calc
    _ = (‖s.X‖:ℂ)*turn (-s.x) + t*((‖s.B‖:ℂ)*turn (-s.x) - (‖s.X‖:ℂ)*turn (-s.x)) := by
      rw [← s.hx.2,← h.2];rfl
    _ = _ := by push_cast;ring

theorem other_poles (hy : s.x < s.y) (hx : 0 < s.x) (hr : 0 < r) :
    1-r*turn (-s.x)/s.A ∈ Complex.slitPlane ∧
    1-r*turn (-s.x)/s.Y ∈ Complex.slitPlane ∧ 1-r*turn (-s.x)/s.Z ∈ Complex.slitPlane := by
  have h₁ := s.x_le
  have h₂ := s.y_le
  have h₃ := s.pos_u
  have h₄ := s.hu
  exact ⟨(s.apart_A hx).slit hr.le,
    ((phase_turn _).separate s.hy (by linarith) (by linarith) (by linarith)).slit hr.le,
    ((phase_turn _).separate s.hz (by linarith) (by linarith) (by linarith)).slit hr.le⟩

theorem pullback_turn : s.wx = turn (-s.x)*turn ((-s.x)/4) := by
  rw [wx,← turn_add]
  congr 1
  ring

end Sector
end HeunSpectralTrees.LowContact

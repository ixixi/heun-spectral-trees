module

public import HeunSpectralTrees.Spatial.Taylor
public import HeunSpectralTrees.Spatial.Derivatives

@[expose] public section

/-! # Uniform errors for the two polynomial integrands -/

namespace HeunSpectralTrees.Spatial

open Set Real

noncomputable section

def appD (x : ℝ) := -2*piHat^2*(1-2*x)*cos12 (piHat*(1-2*x))
def appDD (x : ℝ) :=
  4*piHat^2*(cos12 (piHat*(1-2*x)) - piHat*(1-2*x)*sin11 (piHat*(1-2*x)))

theorem arg_shift {z : ℝ} (hz : |z| ≤ 1) :
    |π*z-piHat*z| ≤ 1/100000 ∧ |piHat*z| ≤ piHat := by
  rw [← sub_mul,abs_mul,abs_mul]
  have hp : 0 ≤ piHat := by unfold piHat; norm_num
  rw [abs_of_nonneg hp]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) hz).trans piHat_bounds.2.1,
    mul_le_of_le_one_right hp hz⟩

theorem scaled_cos {z : ℝ} (hz : |z| ≤ 1) :
    |π^2*cos (π*z)-piHat^2*cos12 (piHat*z)| ≤ 13/10000 := by
  obtain ⟨h₁,h₂⟩ := arg_shift hz
  have h₃ := (Real.abs_cos_sub_cos_le (π*z) (piHat*z)).trans h₁
  have h₄ := (abs_sub_le _ _ _).trans (add_le_add h₃ (cos12_error h₂))
  have h₅ := mul_le_mul piHat_bounds.2.2 (abs_cos_le_one (π*z))
    (abs_nonneg _) (by norm_num)
  have h₆ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg piHat)
  rw [← abs_mul] at h₅
  rw [← abs_of_nonneg (sq_nonneg piHat),← abs_mul] at h₆
  rw [abs_of_nonneg (sq_nonneg piHat)] at h₆
  rw [show π^2*cos (π*z)-piHat^2*cos12 (piHat*z) =
      (π^2-piHat^2)*cos (π*z)+piHat^2*(cos (π*z)-cos12 (piHat*z)) by ring]
  refine (abs_add_le _ _).trans ?_
  unfold piHat at *
  linarith

theorem scaled_sin {z : ℝ} (hz : |z| ≤ 1) :
    |π^2*(π*z*sin (π*z))-piHat^2*(piHat*z*sin11 (piHat*z))| ≤ 17/1000 := by
  obtain ⟨h₁,h₂⟩ := arg_shift hz
  have h₃ := (Real.abs_sin_sub_sin_le (π*z) (piHat*z)).trans h₁
  have h₄ := (abs_sub_le _ _ _).trans (add_le_add h₃ (sin11_error h₂))
  have h₅ : |π^3-piHat^3| ≤ 31/100000 := by
    have hπ := piHat_bounds.1
    have h := mul_le_mul piHat_bounds.2.1
      (show |π^2+π*piHat+piHat^2| ≤ 31 by
        rw [abs_of_nonneg (by unfold piHat; positivity)]
        unfold piHat at *
        nlinarith [Real.pi_pos]) (abs_nonneg _) (by norm_num)
    rw [← abs_mul,show (π-piHat)*(π^2+π*piHat+piHat^2) = π^3-piHat^3 by ring] at h
    linarith
  have h₆ := mul_le_mul h₅ (abs_sin_le_one (π*z)) (abs_nonneg _) (by norm_num)
  have hp : 0 ≤ piHat^3 := by unfold piHat; positivity
  have h₇ := mul_le_mul_of_nonneg_left h₄ hp
  rw [← abs_mul] at h₆
  rw [← abs_of_nonneg hp,← abs_mul] at h₇
  rw [abs_of_nonneg hp] at h₇
  rw [show π^2*(π*z*sin (π*z))-piHat^2*(piHat*z*sin11 (piHat*z)) =
     z*((π^3-piHat^3)*sin (π*z)+piHat^3*(sin (π*z)-sin11 (piHat*z))) by ring, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hz).trans ((abs_add_le _ _).trans ?_)
  unfold piHat at *
  linarith

theorem turn_errors {x : ℝ} (hx : x ∈ Icc 0 1) :
    |turnD x-appD x| ≤ 3/1000 ∧ |turnDD x-appDD x| ≤ 1/10 := by
  have hz : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h₁ := scaled_cos hz
  have h₂ := scaled_sin hz
  have hc : cos (2*π*x) = -cos (π*(1-2*x)) := by
    rw [show 2*π*x = π-π*(1-2*x) by ring,cos_pi_sub]
  have hs : sin (2*π*x) = sin (π*(1-2*x)) := by
    rw [show 2*π*x = π-π*(1-2*x) by ring,sin_pi_sub]
  unfold turnD turnDD appD appDD
  rw [hc,hs]
  constructor
  · have h := mul_le_mul hz h₁ (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_le] at h
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith

end
end HeunSpectralTrees.Spatial

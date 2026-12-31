module
public import HeunSpectralTrees.Phase.Packed0
public import HeunSpectralTrees.Phase.Packed1
public import HeunSpectralTrees.Phase.Packed2
public import HeunSpectralTrees.Phase.Packed3

/-! All coefficients needed by the closed mesh. -/

public section
namespace HeunSpectralTrees.Phase.Grid

theorem correct_all {i : ℕ} (hi : i ≤ 600) : correct i = true := by
  by_cases h0 : i < 150
  · exact range0 (by omega) h0
  by_cases h1 : i < 300
  · exact range1 (by omega) h1
  by_cases h2 : i < 450
  · exact range2 (by omega) h2
  by_cases h3 : i < 600
  · exact range3 (by omega) h3
  rw [show i = 600 by omega]
  decide +kernel

theorem approximate_X {i : ℕ} (hi : i ≤ 600) :
    ‖B₀ (frac i)-embed (rx i)/(scale:ℂ)‖ ≤ 3/10^8 :=
  rounded_X hi (Bool.and_eq_true_iff.mp (correct_all hi)).1

theorem approximate_Y {i : ℕ} (hi : i ≤ 600) :
    ‖B₁ (frac i)-embed (ry i)/(scale:ℂ)‖ ≤ 3/10^8 :=
  rounded_Y hi (Bool.and_eq_true_iff.mp (correct_all hi)).2

end HeunSpectralTrees.Phase.Grid

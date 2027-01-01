module

public import HeunSpectralTrees.Spatial.FiniteRows
public import HeunSpectralTrees.Spatial.Price
public import HeunSpectralTrees.Spatial.Row0
public import HeunSpectralTrees.Spatial.Row1
public import HeunSpectralTrees.Spatial.Row2
public import HeunSpectralTrees.Spatial.Row3
public import HeunSpectralTrees.Spatial.Row4

@[expose] public section

/-! # The spatial cutoff estimates for all finite rows -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Finite.High

theorem finite_row {k : ℕ} (r : Fin 6) (hr : (constants r).HasOrder k) (hk : k < 32) :
    CutBound k ((constants r).d/(2000:ℝ)) (angularUpper k) (rowPrice r) := by
  obtain ⟨r,hr'⟩ := r
  interval_cases r <;> simp [Coefficients.HasOrder, constants] at hr
  · have : k = 5 := by omega
    subst k
    simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert5_checked
  · obtain ⟨h₁,h₂⟩ := hr
    interval_cases k
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert6_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert7_checked
  · obtain ⟨h₁,h₂⟩ := hr
    interval_cases k
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert8_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert9_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert10_checked
  · obtain ⟨h₁,h₂⟩ := hr
    interval_cases k
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert11_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert12_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert13_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert14_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert15_checked
  · obtain ⟨h₁,h₂⟩ := hr
    interval_cases k
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert16_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert17_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert18_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert19_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert20_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert21_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert22_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert23_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert24_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert25_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert26_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert27_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert28_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert29_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert30_checked
    · simpa [rowPrice,constants] using Certificate.row_sound (by decide) cert31_checked
  · omega

end HeunSpectralTrees.Spatial

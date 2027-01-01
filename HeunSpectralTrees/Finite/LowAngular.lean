module

public import HeunSpectralTrees.Finite.LowPanels
public import HeunSpectralTrees.Finite.LowRadialArea
public import HeunSpectralTrees.Finite.LowNormalization

@[expose] public section

/-! # The plane integral and the signed form in the original normalization -/

namespace HeunSpectralTrees.Finite.Low

open HeunSpectralTrees.LowRadial MeasureTheory

noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

theorem plane_area (hk : k = 3 ∨ k = 4) (hQ : Good Q) :
    (∑ i, periods Q i) = 0 ∧
    Real.sin (angle k)^2 * signedForm k (periods Q) = (∫ z, etaSquare Q z) ∧
    0 < (∫ z, etaSquare Q z) ∧ Integrable (etaSquare Q) := by
  obtain ⟨hz,he,hp⟩ := radial_area hk Q hQ
  have hc := radial_energy_plane hQ (eta_sector (by omega) hQ)
  have hh := hc.trans he
  rw [area_normalization hk,← mul_assoc,← sq] at hh
  rw [List.sum_ofFn] at hz
  rw [← hc] at hp
  exact ⟨hz,hh.symm,hp,by
    by_contra h
    exact hp.ne' (integral_undef h)⟩

end
end HeunSpectralTrees.Finite.Low

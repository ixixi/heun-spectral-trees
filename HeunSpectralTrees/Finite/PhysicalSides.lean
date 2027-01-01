module

public import HeunSpectralTrees.Finite.Physical
public import HeunSpectralTrees.LowContact.SectorChart

@[expose] public section

/-! # The common coordinates on the two half-sector boundaries -/

namespace HeunSpectralTrees.Finite

open High.Strip Set Real LowContact.Hull Selection
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {L : ℝ} {Γ : Bool → ℝ → ℂ}

theorem axisLength_pos (hk : 1 < k) (hL : 0 < L) : 0 < axisLength k L :=
  div_pos hL (mul_pos two_pos (tip_sine hk))

theorem sectorRadius_pos (hk : 0 < k) (hL : 0 < L) : 0 < sectorRadius k L :=
  div_pos (mul_pos hL (by positivity)) two_pi_pos

theorem sector_height (hk : 1 < k) (L : ℝ) :
    sectorRadius k L * π/k = axisLength k L * sin (π/k) := by
  have hp := Real.pi_pos
  have hs := tip_sine hk
  have hn : 0 < (k:ℝ) := by positivity
  unfold sectorRadius axisLength
  field_simp

theorem sector_shape (hk : 1 < k) (hL : 0 < L) :
    W (sectorTip k L) = H k (sectorRadius k L) :=
  tip_chart hk (axisLength_pos hk hL) (sector_height hk _)

theorem sector_angle (hk : 1 < k) (hL : 0 < L) : 0 < (sectorTip k L).im := by
  change 0 < (apexTip k (axisLength k L)).im
  rw [apexTip_im]
  exact mul_pos (axisLength_pos hk hL) (tip_sine hk)

theorem sector_radius_eq (hk : 1 < k) (L : ℝ) :
    axisLength k L * sin (π/k)/(π/k) = sectorRadius k L := by
  rw [← sector_height hk]
  have hp := Real.pi_pos
  have hn : 0 < (k:ℝ) := by positivity
  field_simp

theorem sector_height_half (hk : 1 < k) (L : ℝ) :
    axisLength k L * sin (π/k) = L/2 := by
  have hs := tip_sine hk
  unfold axisLength
  field_simp

theorem OneSector.zero {X : Fin (k+1) → ℂ} (d : OneSector k L Γ) (h : AdjacentPair X 0 Γ) :
    d.A 0 = 0 ∧ d.B 0 = 0 := by
  have ha := (d.lower 0 le_rfl).trans ((h.ray false).1 0 le_rfl)
  have hb := (d.upper 0 le_rfl).trans ((h.ray true).1 0 le_rfl)
  simpa using And.intro ha hb

end
end HeunSpectralTrees.Finite

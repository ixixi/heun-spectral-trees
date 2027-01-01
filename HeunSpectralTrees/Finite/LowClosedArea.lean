module

public import HeunSpectralTrees.Finite.LowShoreCycle
public import HeunSpectralTrees.Finite.LowSectorArea
public import HeunSpectralTrees.LowRadial.Sector
public import HeunSpectralTrees.LowRadial.RadialAngular

@[expose] public section

/-! # Area of the closed cycle of radial periods -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set HeunSpectralTrees.LowRadial
open scoped Real

noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

def radialEnergy (Q : Fin (k+1) → ℂ) :=
  ∑ i, sectorArea (eta Q i) (lo Q i) (hi Q i)

theorem radial_energy_pos (hQ : Good Q)
    (d : ∀ i, SectorData (eta Q i) (lo Q i) (hi Q i)) :
    0 < radialEnergy Q := by
  have hgap : ∃ i, 0 < gap Q i := by
    by_contra! hg
    have he : ∑ i, gap Q i ≤ 0 := Finset.sum_nonpos (fun i _ => hg i)
    rw [gap_sum] at he
    linarith [Real.pi_pos]
  obtain ⟨i,hg⟩ := hgap
  have hm : lo Q i < hi Q i := by rw [← sub_pos,sector_gap]; exact hg
  exact Finset.sum_pos' (fun j _ => (d j).area_nonneg (sector_nonempty hQ j))
    ⟨i,Finset.mem_univ i,((d i).sector_area hm).2.2⟩

theorem radial_energy_eq (hk : k = 3 ∨ k = 4) (hQ : Good Q)
    (d : ∀ i, SectorData (eta Q i) (lo Q i) (hi Q i))
    (h₁ : ∀ i x, x < (Q i).re → g Q i x = (phase k 2)⁻¹ * f Q i x)
    (h₂ : ∀ i x, x > (Q i).re → g Q i x = f Q i x)
    (hV : ∀ i, (∫ x in Iic (Q i).re, f Q i x) = periods Q i) :
    (List.ofFn (periods Q)).sum = 0 ∧
      radialEnergy Q = Real.sin (angle k)*area k (List.ofFn (periods Q)) := by
  have hf (i) : Integrable (f Q i) :=
    (d (i-1)).lines _ (right_mem_Icc.mpr (sector_nonempty hQ _))
  have hg (i) : Integrable (g Q i) :=
    (d i).lines _ (left_mem_Icc.mpr (sector_nonempty hQ _))
  have he (i) : f Q (i+1) = lineAt (eta Q i) (hi Q i) := by
    funext x
    simp only [f,lineAt,add_sub_cancel_right]
  have ht (i) : tipValue (f Q (i+1)) = tipValue (g Q i) := by
    rw [he]
    exact (d i).tip_equal (sector_nonempty hQ i)
  obtain ⟨hz,hh⟩ := shore_flux_cycle hk (periods Q) (f Q) (g Q)
    (fun i => (Q i).re) hf hg h₁ h₂ hV ht
  refine ⟨hz,?_⟩
  rw [← hh]
  apply Finset.sum_congr rfl
  intro i _
  rw [he]
  exact (d i).area_eq (sector_nonempty hQ i)

theorem closed_area_of_sectors (hk : k = 3 ∨ k = 4) (hQ : Good Q)
    (d : ∀ i, SectorData (eta Q i) (lo Q i) (hi Q i))
    (h₁ : ∀ i x, x < (Q i).re → g Q i x = (phase k 2)⁻¹ * f Q i x)
    (h₂ : ∀ i x, x > (Q i).re → g Q i x = f Q i x)
    (hV : ∀ i, (∫ x in Iic (Q i).re, f Q i x) = periods Q i) :
    ClosedArea (periods Q) := by
  obtain ⟨hc,he⟩ := radial_energy_eq hk hQ d h₁ h₂ hV
  have hp := radial_energy_pos hQ d
  rw [he] at hp
  exact ⟨hc,pos_of_mul_pos_right hp (sin_pos hk).le⟩

end
end HeunSpectralTrees.Finite.Low

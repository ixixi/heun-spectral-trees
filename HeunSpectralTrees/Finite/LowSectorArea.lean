module

public import HeunSpectralTrees.Finite.LowFluxLimit
public import HeunSpectralTrees.Finite.LowSectorIntegral

@[expose] public section

/-! # Equality and positivity of the sector area, including zero-width sectors -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Topology Complex

noncomputable section

variable {F : ℂ → ℂ} {a b : ℝ}

theorem SectorData.area_limit (d : SectorData F a b) (hab : a < b) :
    Tendsto (fun n => ∫ p in sectorWindow a b n, sectorSquare F p) atTop
      (𝓝 ((shoreFlux (lineAt F a) - shoreFlux (lineAt F b)).im / 2)) := by
  let u (n : ℕ) := a+sectorGap a b n
  let v (n : ℕ) := b-sectorGap a b n
  have hu : ∀ n, u n ∈ Icc a b := fun n => Ioo_subset_Icc_self (gap_inside hab n).1
  have hv : ∀ n, v n ∈ Icc a b := fun n => Ioo_subset_Icc_self (gap_inside hab n).2.1
  have hlo := d.flux_limit hu (left_mem_Icc.mpr hab.le) (gap_limits a b).1
  have hhi := d.flux_limit hv (right_mem_Icc.mpr hab.le) (gap_limits a b).2
  have hp := (d.flux_small d.pos).moving hu hv tendsto_natCast_atTop_atTop
  have hm := (d.flux_small d.neg).moving (t := fun n => -(n:ℝ)) hu hv
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h := ((hlo.sub hhi).add (hp.const_mul I)).sub (hm.const_mul I)
  rw [mul_zero,add_zero,sub_zero] at h
  apply (((continuous_im.tendsto _).comp h).div_const 2).congr
  intro n
  dsimp only [Function.comp_apply,u,v]
  rw [d.stokes (gap_inside hab n).1 (gap_inside hab n).2.1,d.window_value hab n]
  simp

theorem SectorData.sector_area (d : SectorData F a b) (hab : a < b) :
    sectorArea F a b = (shoreFlux (lineAt F a) - shoreFlux (lineAt F b)).im / 2 ∧
    IntegrableOn (sectorSquare F) (sectorStrip a b) ∧ 0 < sectorArea F a b := by
  have hi (n : ℕ) :
      IntegrableOn (sectorSquare F) (sectorWindow a b n) (volume.restrict (sectorStrip a b)) := by
    rw [IntegrableOn,Measure.restrict_restrict_of_subset (window_subset hab n)]
    exact d.window_integrable hab n
  have h := d.area_limit hab
  have he : Tendsto (fun n => ∫ p in sectorWindow a b n, sectorSquare F p
      ∂volume.restrict (sectorStrip a b)) atTop
      (𝓝 ((shoreFlux (lineAt F a) - shoreFlux (lineAt F b)).im / 2)) := by
    exact h.congr fun n => by rw [Measure.restrict_restrict_of_subset (window_subset hab n)]
  have hm := (window_cover a b).integrable_of_integral_tendsto_of_nonneg_ae _ hi
    (ae_of_all _ (fun _ => sq_nonneg _)) he
  exact ⟨(window_cover a b).integral_eq_of_tendsto _ hm he,hm,d.area_pos hab hm⟩

theorem SectorData.area_eq (d : SectorData F a b) (hab : a ≤ b) :
    sectorArea F a b = (shoreFlux (lineAt F a) - shoreFlux (lineAt F b)).im / 2 := by
  rcases hab.eq_or_lt with rfl|h
  · simp [sectorArea,sectorStrip]
  exact (d.sector_area h).1

theorem SectorData.area_nonneg (d : SectorData F a b) (hab : a ≤ b) : 0 ≤ sectorArea F a b := by
  rcases hab.eq_or_lt with rfl|h
  · simp [sectorArea,sectorStrip]
  exact (d.sector_area h).2.2.le

end
end HeunSpectralTrees.Finite.Low

module

public import HeunSpectralTrees.Finite.LowBandLimit
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # The area integral on an open logarithmic sector -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Topology Complex

noncomputable section

def sectorStrip (a b : ℝ) := (univ : Set ℝ) ×ˢ Ioo a b

def sectorWindow (a b : ℝ) (n : ℕ) :=
  Ioc (-(n:ℝ)) (n:ℝ) ×ˢ Ioc (a+sectorGap a b n) (b-sectorGap a b n)

def sectorSquare (F : ℂ → ℂ) (p : ℝ × ℝ) := ‖F (p.1+p.2*I)‖^2

def sectorArea (F : ℂ → ℂ) (a b : ℝ) := ∫ p in sectorStrip a b, sectorSquare F p

variable {F : ℂ → ℂ} {a b : ℝ}

theorem window_cover (a b : ℝ) :
    AECover (volume.restrict (sectorStrip a b)) atTop (sectorWindow a b) := by
  refine ⟨?_,fun _ => measurableSet_Ioc.prod measurableSet_Ioc⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet (sectorStrip a b) from
    MeasurableSet.univ.prod measurableSet_Ioo)] with p hp
  have hh : p.2 ∈ Ioo a b := hp.2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop |p.1|), (gap_limits a b).1.eventually (gt_mem_nhds hh.1),
    (gap_limits a b).2.eventually (lt_mem_nhds hh.2)] with n hn hu hv
  exact ⟨⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩,hu,le_of_lt hv⟩

theorem window_subset (hab : a < b) (n : ℕ) :
    sectorWindow a b n ⊆ sectorStrip a b := by
  obtain ⟨hu,hv,_⟩ := gap_inside hab n
  exact fun _ hp => ⟨mem_univ _,hu.1.trans hp.2.1,hp.2.2.trans_lt hv.2⟩

theorem SectorData.window_integrable (d : SectorData F a b) (hab : a < b) (n : ℕ) :
    IntegrableOn (sectorSquare F) (sectorWindow a b n) := by
  obtain ⟨hu,hv,_⟩ := gap_inside hab n
  let K := Icc (-(n:ℝ)) (n:ℝ) ×ˢ Icc (a+sectorGap a b n) (b-sectorGap a b n)
  have hs : sectorWindow a b n ⊆ K := fun _ hp =>
    ⟨Ioc_subset_Icc_self hp.1,Ioc_subset_Icc_self hp.2⟩
  have hc : ContinuousOn (sectorSquare F) K := by
    intro p hp
    have hh : p.2 ∈ Ioo a b := ⟨hu.1.trans_le hp.2.1,hp.2.2.trans_lt hv.2⟩
    have hd := (d.interior ((p.1:ℂ)+p.2*I) (by simpa using hh)).1
    have h : ContinuousAt (fun q : ℝ × ℝ => (q.1:ℂ)+q.2*I) p := by fun_prop
    exact (((hd.continuousAt.comp (f := fun q : ℝ × ℝ => (q.1:ℂ)+q.2*I) h).norm).pow 2).continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hs

theorem SectorData.window_value (d : SectorData F a b) (hab : a < b) (n : ℕ) :
    (∫ p in sectorWindow a b n, sectorSquare F p) =
      ∫ x in -(n:ℝ)..(n:ℝ), ∫ y in a+sectorGap a b n..b-sectorGap a b n,
        ‖F (x+y*I)‖^2 := by
  rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  simp_rw [intervalIntegral.integral_of_le (gap_inside hab n).2.2.le]
  exact setIntegral_prod (sectorSquare F) (d.window_integrable hab n)

theorem SectorData.area_pos (d : SectorData F a b) (hab : a < b)
    (hi : IntegrableOn (sectorSquare F) (sectorStrip a b)) : 0 < sectorArea F a b := by
  have hs : sectorStrip a b ⊆ Function.support (sectorSquare F) := by
    intro p hp
    have hh : p.2 ∈ Ioo a b := hp.2
    have hn := (d.interior ((p.1:ℂ)+p.2*I) (by simpa using hh)).2
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun p =>
    show 0 ≤ sectorSquare F p from sq_nonneg _) hi).mpr ?_
  rw [inter_eq_self_of_subset_right hs]
  obtain ⟨t,ht⟩ := exists_between hab
  exact (isOpen_univ.prod isOpen_Ioo).measure_pos volume ⟨(0,t),mem_univ _,ht⟩

end
end HeunSpectralTrees.Finite.Low

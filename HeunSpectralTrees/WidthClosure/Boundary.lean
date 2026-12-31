module

public import HeunSpectralTrees.WidthClosure.Growth
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # A scalar boundary test at a first exit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology

variable {a b c v : ℝ} {f : ℝ → ℝ}

theorem push_up (ha : a < b) (hf : HasDerivAt f v b)
    (hh : ∀ s ∈ Ico a b, c < f s) (hs : f b = c → 0 < v) : c < f b := by
  have ht : c ≤ f b := by
    apply ge_of_tendsto (hf.continuousAt.continuousWithinAt (s := Iio b)).tendsto
    filter_upwards [Ioo_mem_nhdsLT ha] with s h using (hh s ⟨h.1.le,h.2⟩).le
  refine ht.lt_of_ne fun e => ?_
  apply (hs e.symm).not_ge
  apply le_of_tendsto hf.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ha)] with t h
  rw [smul_eq_mul,← e]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr h.2.le)
    (sub_nonneg.mpr (hh _ ⟨by linarith [h.1],by linarith [h.2]⟩).le)

theorem push_down (ha : a < b) (hf : HasDerivAt f v b)
    (hh : ∀ s ∈ Ico a b, f s < c) (hs : f b = c → v < 0) : f b < c := by
  exact neg_lt_neg_iff.mp (push_up (f := -f) (a := a) (b := b) (c := -c) ha hf.neg
    (fun s h => neg_lt_neg (hh s h)) (fun e => neg_pos.mpr (hs (neg_injective e))))

theorem stay_in_open {w : ℝ → ℂ} {S : Set ℂ} (ho : IsOpen S)
    (hc : ContinuousOn w (Icc a b)) (ha : w a ∈ S)
    (he : ∀ t ∈ Ioc a b, (∀ s ∈ Ico a t, w s ∈ S) → w t ∈ S) :
    ∀ s ∈ Icc a b, w s ∈ S := by
  intro t ht
  by_contra hn
  have hh : IsCompact (Icc a b ∩ w ⁻¹' Sᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc ho.isClosed_compl) inter_subset_left
  obtain ⟨s,⟨hs,hs'⟩,hm⟩ := hh.exists_isLeast ⟨t,ht,hn⟩
  have hl : a < s := hs.1.lt_of_ne (fun e => hs' (e ▸ ha))
  apply hs'
  apply he s ⟨hl,hs.2⟩
  intro u hu
  by_contra h
  exact hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hs.2⟩,h⟩)

end HeunSpectralTrees.WidthClosure

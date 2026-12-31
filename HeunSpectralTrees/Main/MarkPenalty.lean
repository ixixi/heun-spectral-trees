module

public import HeunSpectralTrees.Main.MarkCompact
import Mathlib.Tactic.Linarith

/-! # Selecting an interior maximum first, then an equality case -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex Metric
variable {k : ℕ} {X : Fin (k+1) → ℂ} {w : ℂ}

def raisedPeak (N : ℝ) (X : Fin (k+1) → ℂ) (w : ℂ) : Prop :=
  badMark X w ∧
    (∀ Y : Fin (k+1) → ℂ, ∀ z : ℂ, badMark Y z → cost N Y z ≤ cost N X w) ∧
    (0 < w.im ∨ (w.im = 0 ∧ ∀ Y : Fin (k+1) → ℂ, divisorProduct Y ≠ 0 →
      ∀ z ∈ periodSet (Y,(0:ℂ)), z.im ≤ 0))

theorem positive_peak (hk : 2 ≤ k) (hx : badMark X w) (hw : 0 < w.im) :
    ∃ N : ℝ, ∃ Y : Fin (k+1) → ℂ, ∃ r : ℂ, raisedPeak N Y r := by
  obtain ⟨X₀,hX₀,_⟩ := scaled_mark hk hx
  obtain ⟨Z,hZ,hmax⟩ := (isCompact_sphere (0 : Fin (k+1) → ℂ) 1).exists_isMaxOn
    ⟨X₀,hX₀⟩ (barrier_continuous hk)
  have hp := barrier_positive.mpr hx.1
  obtain ⟨c,hc⟩ := (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop
    (barrierValue Z / barrierValue X))).exists
  let N := c / w.im
  obtain ⟨Y,r,hr,hm⟩ := cost_maximum hk hx N
  refine ⟨N,Y,r,hr,hm,Or.inl ?_⟩
  by_contra! hh
  have he := hh.antisymm hr.2.2
  have hv : cost N X w ≤ cost N Y r := hm _ _ hx
  rw [cost,cost,he,mul_zero,Real.exp_zero,mul_one,show N*w.im = c by
    exact div_mul_cancel₀ _ hw.ne'] at hv
  obtain ⟨Y',hy,_,he'⟩ := scaled_mark hk hr
  have hz := (div_lt_iff₀ hp).mp hc
  rw [mul_comm (Real.exp _)] at hz
  exact (hz.trans_le hv).not_ge (he'.symm.trans_le (hmax hy))

theorem attained_peak (hk : 2 ≤ k) (hx : badMark X w) :
    ∃ N : ℝ, ∃ Y : Fin (k+1) → ℂ, ∃ r : ℂ, raisedPeak N Y r := by
  by_cases hh : ∃ Y : Fin (k+1) → ℂ, ∃ z : ℂ, badMark Y z ∧ 0 < z.im
  · obtain ⟨Y,z,hz,hi⟩ := hh
    exact positive_peak hk hz hi
  obtain ⟨Y,r,hr,hm⟩ := cost_maximum hk hx 0
  have hs (Z : Fin (k+1) → ℂ) (hd : divisorProduct Z ≠ 0) (z : ℂ)
      (hz : z ∈ periodSet (Z,(0:ℂ))) : z.im ≤ 0 :=
    le_of_not_gt fun h => hh ⟨Z,z,⟨hd,hz,h.le⟩,h⟩
  exact ⟨0,Y,r,hr,hm,Or.inr ⟨(hs Y hr.1 r hr.2.1).antisymm hr.2.2,hs⟩⟩

end HeunSpectralTrees.Transfer

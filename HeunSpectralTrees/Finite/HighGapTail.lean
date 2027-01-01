module

public import HeunSpectralTrees.Finite.HighGap
public import HeunSpectralTrees.Finite.HighTailBox

@[expose] public section

/-! # The log, cost and spatial reduction in the unbounded order range -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory

theorem gap_ge32 {k : ℕ} (hk : 32 ≤ k) {s : ℝ → Profile k} (h : Dynamics s) (e : Ends s)
    {Z₂ spatial err : ℝ} (hs : spatial ≤ 92/100)
    (hlog : Z₂ ≤ (1-Real.exp (-2*(C^2*∫ t, logDensity s t)))/2)
    (hred : err ≤ B*Z₂+1750/1000+spatial+∫ t, costDensity s 5 (last_order hk) t) :
    err < target k - 2/100 := by
  have hs' : spatial ≤ Spatial.rowPrice 5 := hs.trans (by norm_num [Spatial.rowPrice])
  refine gap_of_reduction h e (last_order hk) Generated.row5_root hs' hlog ?_
  simpa [constants] using hred

end HeunSpectralTrees.Finite.High

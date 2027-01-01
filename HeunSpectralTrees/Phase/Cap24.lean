module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 5 and width multiplier 24/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T24 : ℕ → ℕ
  | 0 => 13450
  | 1 => 16740
  | 2 => 30964
  | 3 => 64079
  | 4 => 119906
  | 5 => 204652
  | 6 => 230890
  | 7 => 322464
  | 8 => 475599
  | 9 => 484211
  | 10 => 666051
  | 11 => 904638
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps24 : ∀ i < 16, Cap 5 24 i (T24 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 6354/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 8151/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 16422/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 37679/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 77366/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 143628/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 165278/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 244240/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 385846/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 394103/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 573755/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · refine cap_cell (v := 811937/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T24,hi,exp6,major]
  · exact cap_one 5 24 12
  · exact cap_one 5 24 13
  · exact cap_one 5 24 14
  · exact cap_one 5 24 15

set_option maxHeartbeats 1800000 in
theorem check24 : Certified 5 24 837 true :=
  ⟨T24,caps24,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

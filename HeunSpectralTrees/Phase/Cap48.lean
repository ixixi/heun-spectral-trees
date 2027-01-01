module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 11 and width multiplier 48/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T48 : ℕ → ℕ
  | 0 => 666326
  | 1 => 923932
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps48 : ∀ i < 16, Cap 11 48 i (T48 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 632338/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T48,hi,exp6,major]
  · refine cap_cell (v := 894840/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T48,hi,exp6,major]
  · exact cap_one 11 48 2
  · exact cap_one 11 48 3
  · exact cap_one 11 48 4
  · exact cap_one 11 48 5
  · exact cap_one 11 48 6
  · exact cap_one 11 48 7
  · exact cap_one 11 48 8
  · exact cap_one 11 48 9
  · exact cap_one 11 48 10
  · exact cap_one 11 48 11
  · exact cap_one 11 48 12
  · exact cap_one 11 48 13
  · exact cap_one 11 48 14
  · exact cap_one 11 48 15

set_option maxHeartbeats 1800000 in
theorem check48 : Certified 11 48 972 true :=
  ⟨T48,caps48,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

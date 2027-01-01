module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 10 and width multiplier 44/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T44 : ℕ → ℕ
  | 0 => 293444
  | 1 => 401744
  | 2 => 938676
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps44 : ∀ i < 16, Cap 10 44 i (T44 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 255866/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T44,hi,exp6,major]
  · refine cap_cell (v := 360888/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T44,hi,exp6,major]
  · refine cap_cell (v := 903924/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T44,hi,exp6,major]
  · exact cap_one 10 44 3
  · exact cap_one 10 44 4
  · exact cap_one 10 44 5
  · exact cap_one 10 44 6
  · exact cap_one 10 44 7
  · exact cap_one 10 44 8
  · exact cap_one 10 44 9
  · exact cap_one 10 44 10
  · exact cap_one 10 44 11
  · exact cap_one 10 44 12
  · exact cap_one 10 44 13
  · exact cap_one 10 44 14
  · exact cap_one 10 44 15

set_option maxHeartbeats 1800000 in
theorem check44 : Certified 10 44 949 true :=
  ⟨T44,caps44,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

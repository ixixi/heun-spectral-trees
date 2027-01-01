module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 8 and width multiplier 36/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T36 : ℕ → ℕ
  | 0 => 65077
  | 1 => 86952
  | 2 => 191964
  | 3 => 464170
  | 4 => 977178
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps36 : ∀ i < 16, Cap 8 36 i (T36 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 46380/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T36,hi,exp6,major]
  · refine cap_cell (v := 63881/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T36,hi,exp6,major]
  · refine cap_cell (v := 153614/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T36,hi,exp6,major]
  · refine cap_cell (v := 411129/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T36,hi,exp6,major]
  · refine cap_cell (v := 922371/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T36,hi,exp6,major]
  · exact cap_one 8 36 5
  · exact cap_one 8 36 6
  · exact cap_one 8 36 7
  · exact cap_one 8 36 8
  · exact cap_one 8 36 9
  · exact cap_one 8 36 10
  · exact cap_one 8 36 11
  · exact cap_one 8 36 12
  · exact cap_one 8 36 13
  · exact cap_one 8 36 14
  · exact cap_one 8 36 15

set_option maxHeartbeats 1800000 in
theorem check36 : Certified 8 36 922 true :=
  ⟨T36,caps36,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

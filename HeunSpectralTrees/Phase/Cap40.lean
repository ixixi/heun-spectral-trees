module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 9 and width multiplier 40/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T40 : ℕ → ℕ
  | 0 => 134112
  | 1 => 182082
  | 2 => 413889
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps40 : ∀ i < 16, Cap 9 40 i (T40 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 106290/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T40,hi,exp6,major]
  · refine cap_cell (v := 148741/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T40,hi,exp6,major]
  · refine cap_cell (v := 367911/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T40,hi,exp6,major]
  · exact cap_one 9 40 3
  · exact cap_one 9 40 4
  · exact cap_one 9 40 5
  · exact cap_one 9 40 6
  · exact cap_one 9 40 7
  · exact cap_one 9 40 8
  · exact cap_one 9 40 9
  · exact cap_one 9 40 10
  · exact cap_one 9 40 11
  · exact cap_one 9 40 12
  · exact cap_one 9 40 13
  · exact cap_one 9 40 14
  · exact cap_one 9 40 15

set_option maxHeartbeats 1800000 in
theorem check40 : Certified 9 40 938 true :=
  ⟨T40,caps40,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

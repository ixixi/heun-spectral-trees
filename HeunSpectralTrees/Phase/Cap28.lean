module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 6 and width multiplier 28/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T28 : ℕ → ℕ
  | 0 => 20216
  | 1 => 25778
  | 2 => 50940
  | 3 => 112913
  | 4 => 221250
  | 5 => 388871
  | 6 => 441269
  | 7 => 626288
  | 8 => 961968
  | 9 => 986668
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps28 : ∀ i < 16, Cap 6 28 i (T28 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 11171/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 14683/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 31610/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 77691/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 167012/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 318967/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 368984/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 552444/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 884752/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · refine cap_cell (v := 904240/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T28,hi,exp6,major]
  · exact cap_one 6 28 10
  · exact cap_one 6 28 11
  · exact cap_one 6 28 12
  · exact cap_one 6 28 13
  · exact cap_one 6 28 14
  · exact cap_one 6 28 15

set_option maxHeartbeats 1800000 in
theorem check28 : Certified 6 28 866 true :=
  ⟨T28,caps28,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

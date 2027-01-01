module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 5 and width multiplier 16/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T16 : ℕ → ℕ
  | 0 => 806
  | 1 => 990
  | 2 => 1788
  | 3 => 3707
  | 4 => 7251
  | 5 => 13450
  | 6 => 15574
  | 7 => 23736
  | 8 => 39919
  | 9 => 40920
  | 10 => 64079
  | 11 => 98354
  | 12 => 144690
  | 13 => 204652
  | 14 => 279351
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps16 : ∀ i < 16, Cap 5 16 i (T16 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 255/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 323/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 636/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 1463/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 3144/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 6354/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 7508/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 12131/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 21940/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 22569/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 37679/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 61590/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 96099/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 143628/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · refine cap_cell (v := 206448/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T16,hi,exp6,major]
  · exact cap_one 5 16 15

set_option maxHeartbeats 1800000 in
theorem check16 : Certified 5 16 818 false :=
  ⟨T16,caps16,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

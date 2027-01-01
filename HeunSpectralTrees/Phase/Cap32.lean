module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 7 and width multiplier 32/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T32 : ℕ → ℕ
  | 0 => 34404
  | 1 => 44959
  | 2 => 94527
  | 3 => 221115
  | 4 => 446199
  | 5 => 803351
  | 6 => 924746
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps32 : ∀ i < 16, Cap 7 32 i (T32 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 21767/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T32,hi,exp6,major]
  · refine cap_cell (v := 29322/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T32,hi,exp6,major]
  · refine cap_cell (v := 67165/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T32,hi,exp6,major]
  · refine cap_cell (v := 174158/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T32,hi,exp6,major]
  · refine cap_cell (v := 385012/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T32,hi,exp6,major]
  · refine cap_cell (v := 747018/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T32,hi,exp6,major]
  · refine cap_cell (v := 866878/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T32,hi,exp6,major]
  · exact cap_one 7 32 7
  · exact cap_one 7 32 8
  · exact cap_one 7 32 9
  · exact cap_one 7 32 10
  · exact cap_one 7 32 11
  · exact cap_one 7 32 12
  · exact cap_one 7 32 13
  · exact cap_one 7 32 14
  · exact cap_one 7 32 15

set_option maxHeartbeats 1800000 in
theorem check32 : Certified 7 32 896 true :=
  ⟨T32,caps32,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

module

public import HeunSpectralTrees.Phase.CapLimit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Mass and comparison certificates for order 5 and width multiplier 21/4. -/

namespace HeunSpectralTrees.Phase.Cells

def T21 : ℕ → ℕ
  | 0 => 5220
  | 1 => 6486
  | 2 => 12027
  | 3 => 25396
  | 4 => 49379
  | 5 => 88725
  | 6 => 101517
  | 7 => 148024
  | 8 => 230890
  | 9 => 235700
  | 10 => 339641
  | 11 => 475599
  | 12 => 640065
  | 13 => 838144
  | _ => 1000000

set_option maxHeartbeats 2200000 in
theorem caps21 : ∀ i < 16, Cap 5 21 i (T21 i) := by
  intro i hi'
  interval_cases i
  · refine cap_cell (v := 2162/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 2769/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 5594/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 13102/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 27970/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 54715/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 63873/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 98663/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 165278/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 169297/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 259577/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 385846/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 547586/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · refine cap_cell (v := 747512/1000000) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [T21,hi,exp6,major]
  · exact cap_one 5 21 14
  · exact cap_one 5 21 15

set_option maxHeartbeats 1800000 in
theorem check21 : Certified 5 21 823 true :=
  ⟨T21,caps21,by unfold Limit; decide +kernel⟩

end HeunSpectralTrees.Phase.Cells

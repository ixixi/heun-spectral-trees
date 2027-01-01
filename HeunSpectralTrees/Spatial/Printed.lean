module

public import HeunSpectralTrees.Spatial.AllFinite
public import HeunSpectralTrees.Spatial.LogShift

@[expose] public section

/-! # The exact constants and the number of cubic cells -/

namespace HeunSpectralTrees.Spatial

theorem integral_at_one :
    lossPrim 1 = 96825155431261/150117385017600 ∧ lossPrim 1 < 645/1000 := by
  norm_num [lossPrim,logSum,logTerm]

theorem shift_arithmetic :
    4*(9.87:ℝ)*0.645/(3*2.3) = 42441/11500 ∧ (42441:ℝ)/11500 < 3.691 := by
  norm_num

theorem number_cells :
    ([cert5,cert6,cert7,cert8,cert9,cert10,cert11,cert12,cert13,cert14,cert15,cert16,cert17,cert18,cert19,cert20,cert21,cert22,cert23,cert24,cert25,cert26,cert27,cert28,cert29,cert30,cert31].map
       (fun z => z.pieces.length)).sum = 546 := by decide +kernel

end HeunSpectralTrees.Spatial

module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_L : Verified 2 ⟨⟨0,562500000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x18f8178e43898e1418dc80)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

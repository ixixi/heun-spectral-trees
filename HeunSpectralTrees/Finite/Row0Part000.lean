module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUUUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 11) (bits := 0x1e04c2ec60702863030b1b1c18dc042713881713882b4e303a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUUUL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x18ac50c630a616318185318086302b4e2b1022)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUUU : Verified 0 ⟨⟨900000000,1200000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_UUUUU row0_UUUUL

end HeunSpectralTrees.Finite.High.Generated

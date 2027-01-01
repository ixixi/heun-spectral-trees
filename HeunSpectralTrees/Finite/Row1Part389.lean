module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0e06c60701630b0c56308630b73831c0b1818584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0e02e0616c626381631380b0e706381638380b631318839c40b9c418e0584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULULUUUUU row1_ULUUULULUUUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e63132c6311631318990c63631a631b1c0d16313188b1898c0c604c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUULL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e371a2c6271b8d10c61630a631b18d1713188b1c0d8c606886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULULUUUULU row1_ULUUUULLULULUUUULL

end HeunSpectralTrees.Finite.High.Generated

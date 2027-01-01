module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULLUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d630a0c6263502c61630a630b18506b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULLUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620e263102c6a6b850635358c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULLU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULLULUULLUU row1_ULUULLULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae34e3631a0d710738832c626353635358c2986313189b1898c54c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLULUULLU row1_ULUULLULUULLL

end HeunSpectralTrees.Finite.High.Generated

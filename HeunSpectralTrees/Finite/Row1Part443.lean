module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULLUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c54d630a0c6263d02c61630a630b185071b18d318d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a0c6263502c61630a630b18506b8d38d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLUULLUU row1_ULUUULLLUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULLLUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c62638110c61630a630b81c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULLLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c61630a0d630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUULLLUU row1_ULUUULLLUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d6a0c6a6b502e1630a630b1850630b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLUULLLU row1_ULUUULLLUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLUULLU row1_ULUUULLLUULLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e610e273086e6171388730b89c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2e2716c62711631388b0c62711631388b63813188b818d098c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULUULLUUU row1_ULUUUULUUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e2c61730b0c61730b738b89c584c636b586b14358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULUULLUU row1_ULUUUULUUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af4c63630a0e263502c626313738b9c586353d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6a0c682c6a6b18d07318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULUULLLU row1_ULUUUULUUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULUULLU row1_ULUUUULUUULUULLL

end HeunSpectralTrees.Finite.High.Generated

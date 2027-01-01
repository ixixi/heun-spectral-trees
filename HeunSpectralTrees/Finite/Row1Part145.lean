module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2e616c627163138b0c6271631388b63813188b1c098c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULLULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e063026c6263132c686b42634358a137031a13818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULLULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634f631a2c703703181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULLUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLULLULU row1_ULUUUULUUUULLULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULLULLUU row1_ULUUUULUUUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ad4c62710c62711738b98584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4e22f631a63d10e271373996313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULLULLLU row1_ULUUUULUUUULLULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLULLU row1_ULUUUULUUUULLULLL

end HeunSpectralTrees.Finite.High.Generated

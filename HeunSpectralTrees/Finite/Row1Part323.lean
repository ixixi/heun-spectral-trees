module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULLUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0d63084d6308630b18426c616308630b1c42630b9c6431c5c6e32130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c686b426d6286b18426b18431858c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULLULLUU row1_ULUUUULLUUUUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e06e063034c60634263435a130c60630263435a136b435a135c21c2c610984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULLULLU row1_ULUUUULLUUUUULLULLL

end HeunSpectralTrees.Finite.High.Generated

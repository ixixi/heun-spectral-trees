module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUUULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e616c627163138b0c6271631388b6313188b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUUULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132c702630318136381381c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUUULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626e27132c6263813631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLUUULLU row1_ULUUUULUUULLLUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLLUUULU row1_ULUUUULUUULLLUUULL

end HeunSpectralTrees.Finite.High.Generated

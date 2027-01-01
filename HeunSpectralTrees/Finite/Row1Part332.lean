module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c48e371871b8c22f1b8d14631381c09b8e6431818c4c620dc7132116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c626c6263132c6313631318990c630363035a1963181b181ce0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6e32e37190c71971b8c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUULLULLU row1_ULUUUULLUUUULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUULLULU row1_ULUUUULLUUUULLULL

end HeunSpectralTrees.Finite.High.Generated

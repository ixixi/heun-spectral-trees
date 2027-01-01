module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684d70870b18426d6a70b850630b18531858f2830)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684d686b8426d686b4270b18431858c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUULLLU row1_ULUUUULLUUUUULUULLLL

end HeunSpectralTrees.Finite.High.Generated

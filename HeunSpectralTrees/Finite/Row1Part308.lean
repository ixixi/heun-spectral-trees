module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0d7084c56308630b18426c616308630b1842630bdc6439e5ee32130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684d686b18426d63086b1842630b1843185ce2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUULULU row1_ULUUUULLUUUUULUULULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUUUUU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨179687500,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac610c6173084c56308630b98426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUUUUL : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨171875000,179687500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710e7163138884e61713887138b189c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUUUU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUUULUUUUUUUUU row0_ULUUUULUUUULUUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUUUL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173084c56308630b98426d686b1426b4358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUUUUUUU row0_ULUUUULUUUULUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUULU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173084c56308630b98426d686b436b14358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUULL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d686d6286b1434c60630363431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUUUUULU row0_ULUUUULUUUULUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUUUUUUU row0_ULUUUULUUUULUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

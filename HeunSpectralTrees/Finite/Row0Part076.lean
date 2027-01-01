module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULLUUU : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨164062500,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac610c6163084c56308630b98426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULLUUL : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨156250000,164062500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e610e61713884c617388730b189c426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULLUU : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUUULUUUULLUUU row0_ULUUUULUUUULUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULLUL : Verified 0 ⟨⟨1162500000,1171875000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084c56308630b18426d686b1426b4358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUUULLUU row0_ULUUUULUUUULUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULLLU : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084c56308630b18426d686b436b14358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULLLL : Verified 0 ⟨⟨1162500000,1171875000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d686d686b1434c60630363431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUUULLLU row0_ULUUUULUUUULUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUUUULLU row0_ULUUUULUUUULUUUULLL

end HeunSpectralTrees.Finite.High.Generated

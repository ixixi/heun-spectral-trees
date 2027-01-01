module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨164062500,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac610c617b884c617308730bdc426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULULUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨156250000,164062500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f710e7171bc84e61631bc871bcb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULLUULULUUU row1_ULUUUULUUUULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084d6308630b98426c686b1426b4358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLUULULUU row1_ULUUUULUUUULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULULLU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084c56308630b98426d686b18426b14358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULULLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c686b1426e063027031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLUULULLU row1_ULUUUULUUUULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLUULULU row1_ULUUUULUUUULLUULULL

end HeunSpectralTrees.Finite.High.Generated

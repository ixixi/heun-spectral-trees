module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad4e63110c6163ca63138dc6886f98c4ca10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c61708630b8426f31a9a10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULULULUU row1_ULUUUULLUUUUULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c73639a428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLUUUUULULULU row1_ULUUUULLUUUUULULULL

end HeunSpectralTrees.Finite.High.Generated

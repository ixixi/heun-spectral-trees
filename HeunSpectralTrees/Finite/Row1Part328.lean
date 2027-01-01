module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e73288d786b8c2630b1c431ad8f213789cf4d082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e73288c606b42630b18831858c213798c4d082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUULULULUU row1_ULUUUULLUUUULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e68c626313639a02c7346313189b1cd014)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUULULULU row1_ULUUUULLUUUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨93750000,109375000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

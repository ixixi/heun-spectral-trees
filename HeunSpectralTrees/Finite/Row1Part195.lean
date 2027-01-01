module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c5630a0c5630a630b18506c6263116313188863813188b8d8c698e34434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e0630270318116c63026311163035a1318d8c68b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c70263116c6263116318131888b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUULLLLU row1_ULUUUULUUULLUULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLUULLLU row1_ULUUUULUUULLUULLLL

end HeunSpectralTrees.Finite.High.Generated

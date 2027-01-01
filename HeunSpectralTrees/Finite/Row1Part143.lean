module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce6c7a2c62711631388b0c62631371389963813188b1c098c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04e063026c6263132c60634263435a137031813818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132c7027031813631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLUULLLU row1_ULUUUULUUUULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULLUULLU row1_ULUUUULUUUULLUULLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c42c6214c626238d8116e471b0318da116352318dc18c606e308b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c622c62963180a0c5634263181171b1a0b18dad0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae10c563086c56308630b18a434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULULULLLU row1_ULUUUULLUULULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,109375000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULULULLU row1_ULUUUULLUULULULLL

end HeunSpectralTrees.Finite.High.Generated

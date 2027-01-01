module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e22d71063114e07026381163135a83898d40a0c57130a7130b1c098c4502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c2c6863114c6263116b8835c0a0c57308730b189c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULUULLLU row1_ULUUULLULUULLLL

end HeunSpectralTrees.Finite.High.Generated

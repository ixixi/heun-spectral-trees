module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4e22c7071163114c61630a631516313188b818c08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULULLL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c7a2c626b5063038994d686b42631b1a117383188b1a18d08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULULULLU row4_UULUULULULLL

end HeunSpectralTrees.Finite.High.Generated

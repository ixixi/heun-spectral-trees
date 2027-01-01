module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e0c602e7063014d706b1422e7063817383180a63030b1818510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e610c6163084c76318631b18c22e7073816303180a631b18c318d8c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULULULUU row4_UULUULULULUL

end HeunSpectralTrees.Finite.High.Generated

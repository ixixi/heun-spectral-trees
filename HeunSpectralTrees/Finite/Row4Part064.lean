module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLLUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2f086318594d6350703a1978b1c4358c418c2d70a0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac7194e07196303818e0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULLLLLUU row4_UULUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c7022c638318110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULUULLLLLU row4_UULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULULUU : Verified 4 ⟨⟨796875000,929687500⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1caec563a8380a7812b0f1072)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

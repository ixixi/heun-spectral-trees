module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULLUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2d4c60e170b6385a635b8d02f1606335a9b1cc14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULLUULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c62c63110c6270b8536313185c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULLUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e14e170a0ea6318536b8531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULLUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULLULLUULU row4_UULUULLULLUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULLUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLULLUUU row4_UULUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULLUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc0e06b18832c606319bcc14c46319b181631980a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULLULLUU row4_UULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULLL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c620c62785863038422f163123189110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULUULLULLU row4_UULUULLULLL

end HeunSpectralTrees.Finite.High.Generated

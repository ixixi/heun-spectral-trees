module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULLUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c2e14c60e163180b70b18c5a6385b1ad02c63170631385c29b98e2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULLUULU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c622c63110d6270b853630313185c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULLUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e14e170a0c6a70b8506b18531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULLUUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULLULLUULU row3_UULUULLULLUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULLUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLULLUUU row3_UULUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULLUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce0c7071318832c606319b18cc14c463189bcc163cdc0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLULLUU row3_UULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULLL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c663107318026313189202)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULLULLU row3_UULUULLULLL

end HeunSpectralTrees.Finite.High.Generated

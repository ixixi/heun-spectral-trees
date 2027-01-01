module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUULUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨31250000,62500000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c7014c63016318ca0c630b630b185a630b185b185c0c602d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUULUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨31250000,62500000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e14e36380a0e2753635358c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLLUULUU row1_ULUULULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e30f63582c70a70b185070b18d318d8c616814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLLUULU row1_ULUULULLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c44c70a63188863188b18c4422c62638bc43c5c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,31250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e02c6071318814c70b18816231898e20a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,31250000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLLULU row1_ULUULULLLULL

end HeunSpectralTrees.Finite.High.Generated

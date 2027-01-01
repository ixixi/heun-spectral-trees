module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULLUU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨250000000,500000000⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac5702b187014)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULLULU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c634e8630b2e36343185a631a131c0990c616b8185063b1858c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULLULL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨250000000,500000000⟩,⟨0,250000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x1c794c7016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULLUL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨250000000,500000000⟩,⟨0,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULULLULU row1_ULULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULLU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨250000000,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULULLUU row1_ULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULLLUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ac630863c14c6bd8427a116c636b1d8435aa1a63818d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULLLUULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e10c6b630ba1d0584d6b08635b18cb18c29c0e02d8d0e2a6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULLLUULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1af190c638597c0b1c21e20c71a2c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULLLUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULLLUULU row1_ULULLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULLLUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULLLUUU row1_ULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULLLUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1fc84c758718c2132f630b185a718d31cb2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULLLU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULULLLUU row1_ULULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULLLL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨0,250000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x1f90e862b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULLL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨0,250000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULULLLU row1_ULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULULL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULLU row1_ULULLL

end HeunSpectralTrees.Finite.High.Generated

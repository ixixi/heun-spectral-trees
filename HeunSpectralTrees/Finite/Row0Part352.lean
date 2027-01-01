module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULLUUU : Verified 0 ⟨⟨900000000,1050000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6f026163430c7002)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLUULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c797bc84c6342631a132c6163c380a631538196)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLUULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d63084c6863432c6863016303196)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLUUL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULLUULU row0_ULULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULLUU : Verified 0 ⟨⟨900000000,1050000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULLUUU row0_ULULLUUL

end HeunSpectralTrees.Finite.High.Generated

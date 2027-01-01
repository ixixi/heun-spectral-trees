module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULULU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6284e31a2e34263416c62856)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULULLU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨0,250000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c0e06318432f797ab2fde13588c632997430b18a185bd09c0ad8e590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULULLL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨0,250000000⟩,⟨0,125000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x1c0c6162b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULULL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨0,250000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULULULLU row1_ULULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨0,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULULU row1_ULULULL

end HeunSpectralTrees.Finite.High.Generated

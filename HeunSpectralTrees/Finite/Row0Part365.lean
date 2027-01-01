module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLULU : Verified 0 ⟨⟨750000000,900000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18d0c616e063196b0b631a1381c0cb1858c6584c631427016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLULL : Verified 0 ⟨⟨750000000,900000000⟩,⟨0,250000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18c632e06359635e02138dc0c628688635b185b85d0c6329c684c72c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUL : Verified 0 ⟨⟨750000000,900000000⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLULU row0_ULLULL

end HeunSpectralTrees.Finite.High.Generated

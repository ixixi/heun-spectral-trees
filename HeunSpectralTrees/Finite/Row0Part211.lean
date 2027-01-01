module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6d634c6362b5a0c627363138982f63a63b18d063131e816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLUUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec634c7631a0e263713982c6a631d071318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLUUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUULLUUUU row0_ULUUULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLUUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4c7a0c763182e71063016f63a7b18d0731b9ac163131a839c40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUULLUUU row0_ULUUULUULLUUL

end HeunSpectralTrees.Finite.High.Generated

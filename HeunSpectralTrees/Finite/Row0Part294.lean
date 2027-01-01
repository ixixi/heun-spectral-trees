module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUUUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d0c62a0c6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUUUL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18ac6c76b18701702b4d6b186172b15bd858c6f283dae0a7031dc4c21388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULUUUU row0_ULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac6e06162b4c616b6b18c31a0b8185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6c562b0e0632c630a6315362b1a185315c0c29871318a835c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULULL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c72d63630b15863438194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULUL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUULUULULU row0_ULUULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULUULUU row0_ULUULUULUL

end HeunSpectralTrees.Finite.High.Generated

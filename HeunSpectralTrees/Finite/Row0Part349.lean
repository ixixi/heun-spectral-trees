module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e0614c6163038ca0c606b42631b18d163035a1318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c63026318110c60630263035a1163031813181ad0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULLLLUUUUU row0_ULULULLLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac614d630a0d630a630b18502c62631163131888630b1c6531858e32814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULLLLUUUU row0_ULULULLLLUUUL

end HeunSpectralTrees.Finite.High.Generated

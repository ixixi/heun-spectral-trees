module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULLUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6e32c636319713185b5ac84e0639631b15ac3d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULLULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c614c630a6c61703ca630b1a18e530c7a6b18d063d358c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULLULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨250000000,375000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c50c63086e87432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUULUULLULU row0_ULUULUULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULUULLUU row0_ULUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c616d6b713a98638c318c6194e0630bde42630b185ac2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULUULL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUULUULLU row0_ULUULUULLL

end HeunSpectralTrees.Finite.High.Generated

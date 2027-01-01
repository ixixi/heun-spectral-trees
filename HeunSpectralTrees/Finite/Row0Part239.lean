module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6a0c6163086c6a6b5063131c0b0c7710703196303de13189c4c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f0e363184c787b8c22d78631b18c263c3d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c7a0e263d02c606bc27031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLLUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULLLLULU row0_ULUUULULLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULLLLUU row0_ULUUULULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac614c627116e07036318532c6170318ca630b1818c6536313189b1858c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLLLU row0_ULUUULULLLLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c2c616c627117130b0c563630b8182e261631388638816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac6c5631a0c76b182c563107016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUUULU row0_ULUUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac6c6162b0c6162b630b1584c76318631b58c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUUUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6d634c6362b1a0d63a7b1d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUUULUUUUU row0_ULUUULUUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1af0c763184e063422c76318631b158c263c3d8e110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUULUUUU row0_ULUUULUUULUUUL

end HeunSpectralTrees.Finite.High.Generated

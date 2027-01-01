module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c616c61630b4e061630b630380b8185a0c563630b15a630b15b1858ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac6c6162b4c6162b630b185a0c6a63136b15318982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUUULULUUU row0_ULUUULUUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac6c6162b0c6162b630b18584c76318631b158c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec630c6362b184f63863b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUUULULULU row0_ULUUULUUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUULULUU row0_ULUUULUUULULUL

end HeunSpectralTrees.Finite.High.Generated

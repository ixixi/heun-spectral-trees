module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c6363194c636319631b18ca0c636b1a6b1b158ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b4c61630b630b185a0c56b630b15a630b15b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULUULLULUUU row0_ULUUULUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f610f61631bc84d63863b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c56b4d6b630b15a0c7631a631b58d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULUULLULULU row0_ULUUULUULLULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUULLULUU row0_ULUUULUULLULUL

end HeunSpectralTrees.Finite.High.Generated

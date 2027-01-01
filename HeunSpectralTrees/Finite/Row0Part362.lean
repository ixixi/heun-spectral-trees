module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUUUUUU : Verified 0 ⟨⟨881250000,900000000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c602e27197138c84c6b63586b185b58c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUUUUUL : Verified 0 ⟨⟨862500000,881250000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e79738c84c60630b6b5b58c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUUUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULLULUUUUUU row0_ULLUULLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUUUUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c6163180a0c6363185a631b818c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULLULUUUUU row0_ULLUULLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUUUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c63022c6302638d10c606b842631b18c0d1634385c21318d8c606884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUULLULUUUU row0_ULLUULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUULUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨15625000,31250000⟩,⟨875000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c70b0c630b63138c84c719638c863138cb189c6420)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUULUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨0,15625000⟩,⟨875000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c63014c6163180a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUULU : Verified 0 ⟨⟨862500000,900000000⟩,⟨0,31250000⟩,⟨875000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULLULUULUU row0_ULLUULLULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUULL : Verified 0 ⟨⟨862500000,900000000⟩,⟨0,31250000⟩,⟨750000000,875000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c70a0c70b70b84270b8431c58e2102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULLULUULU row0_ULLUULLULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULLULUUU row0_ULLUULLULUUL

end HeunSpectralTrees.Finite.High.Generated

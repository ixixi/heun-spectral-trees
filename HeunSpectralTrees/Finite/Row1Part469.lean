module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨46875000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c63014c60630263839c6116c63016310a630318138dc61c6e308b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨31250000,46875000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c626c6263132c6236318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULULLLUUUUUU row1_ULUULULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨46875000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c7016303180a6c616380a63031a0b181ce30530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUUULL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨31250000,46875000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c602c63194c6263318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULULLLUUUULU row1_ULUULULLLUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLLUUUUU row1_ULUULULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUULU : Verified 1 ⟨⟨947916666,984374999⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c602c63014c62631318990c61630b63431c05a630b1853818c058c0c602982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c70163180a0c630b70b185a70b185b1858e02d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLLUUULU row1_ULUULULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLLUUUU row1_ULUULULLLUUUL

end HeunSpectralTrees.Finite.High.Generated

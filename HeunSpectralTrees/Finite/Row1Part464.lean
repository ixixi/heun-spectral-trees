module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUULUU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e2c790c79638c84c636318631b1cc1631b18c31cd8c6260a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUULUL : Verified 1 ⟨⟨984374999,1002604166⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163884e631071b8c171b18c318d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLUULUULUU row1_ULUULULLUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUULLU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c610c6163084d7107388171318c38d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUULLL : Verified 1 ⟨⟨984374999,1002604166⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6063016e1630863831c60b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUULL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLUULUULLU row1_ULUULULLUULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUULUULU row1_ULUULULLUULUULL

end HeunSpectralTrees.Finite.High.Generated

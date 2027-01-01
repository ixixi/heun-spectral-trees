module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUUUUU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c616b086c617388730b89c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUUUUL : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c7363990c713639973189b98c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUUUU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULULLUUUUUUUUU row1_ULUULULLUUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUUUL : Verified 1 ⟨⟨984374999,1002604166⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac56c61630b0c61630b631b18c84d686b14362b18431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLUUUUUUUU row1_ULUULULLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUULU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6d62b0d630b631b18c84c686b436b1843158c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUULL : Verified 1 ⟨⟨984374999,1002604166⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2d610e716b584e062b63431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLUUUUUULU row1_ULUULULLUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUUUUUUU row1_ULUULULLUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

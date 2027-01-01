module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLULUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad2e27110e2631071318816e271163131888631318831898d40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLULUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c7363990c7363996b189b98c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULULLULUU row1_ULUUUULLULULLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cf2e37190e371971b8c84d708630b184370b8431858e21a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULULLULU row1_ULUUUULLULULLULL

end HeunSpectralTrees.Finite.High.Generated

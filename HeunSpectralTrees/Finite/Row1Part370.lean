module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLUUUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨78125000,93750000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363990c7116318886313185b1898c2c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLUUUUL : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨78125000,93750000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263990c626381063531858c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLUUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULULLUUUUU row1_ULUUUULLULULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLUUUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20e7102c626310631318816e263106313188163131c431898d40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLUUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULULLUUUU row1_ULUUUULLULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae10c6163086e1708630b1c434e170870b842638b18c44318c458e32130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULULLUUU row1_ULUUUULLULULLUUL

end HeunSpectralTrees.Finite.High.Generated

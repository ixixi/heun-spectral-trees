module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c627190e271971b8c84d6b6b18586b185b58c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c710c6173884c616358635b5ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLUUULUULUU row1_ULUUULLLUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610c6163084d628630b18422c617388638b9c42630b1ac31adac56110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUUULUULU row1_ULUUULLLUUULUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e3631a638d10c631a63d1631b18d38d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c6263110c62711638d318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLUUUUUUU row1_ULUUUULLULLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e690c6173886e717138887138b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLUUUUUU row1_ULUUUULLULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c626d6286b18434c70262b1a13730b9c439c5c4e21a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨109375000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLUUUUU row1_ULUUUULLULLUUUUL

end HeunSpectralTrees.Finite.High.Generated

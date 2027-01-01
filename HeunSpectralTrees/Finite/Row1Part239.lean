module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18af614c63616343ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1af0f63084e063422c617308730b189c426bc31d8c6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULLUUUUU row1_ULUUUULUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac60614c68616b18831a0a0c6286b1422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULLUUUU row1_ULUUUULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c63614c6361631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1af0c602f631863414c636b586bc16b5b58ac318d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULLUULUU row1_ULUUUULUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c60614c68796b18831a0a0d62862bd8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULLUULU row1_ULUUUULUULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULLUUU row1_ULUUUULUULLUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c60614c62716b8831a0a0c6163430a63138b898c418d0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac50c622c6173086b8814c6a738871318817138b1898c443985c4e20a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0e22c563086b8814e263506b881738b9c431898d40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULLLLUULU row1_ULUUUULULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULLLLUUU row1_ULUUUULULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ae2614e2616b88388a0c57130a7130b98c418c4506c686b184263435cc2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULLLLUU row1_ULUUUULULLLLUL

end HeunSpectralTrees.Finite.High.Generated

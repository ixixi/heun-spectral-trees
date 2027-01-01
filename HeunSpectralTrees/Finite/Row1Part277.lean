module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4c2c7026381363194c702713639634358a13a9ac541b1c09c4ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac68614c62617131a83188a0c563430a63130b89cc218c4506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d0d7284e86b1426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULLULUUU row1_ULUUUULULLULUUL

end HeunSpectralTrees.Finite.High.Generated

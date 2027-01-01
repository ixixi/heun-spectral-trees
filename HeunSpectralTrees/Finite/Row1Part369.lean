module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e7328c606070b0263180b84318c05e2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULULUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e16c70b4c70b6385a0c630b63185a70318131858e02982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULULULUUU row1_ULUUUULLULULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604e717318886e463131188990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULULULUU row1_ULUUUULLULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULULLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c8c6236311a2f391473031c5c41b189818e22e10d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c63016c6070b8434c63639863189b98c4c1639b18c4c318c4dcc6160a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULULULLU row1_ULUUUULLULULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULULULU row1_ULUUUULLULULULL

end HeunSpectralTrees.Finite.High.Generated

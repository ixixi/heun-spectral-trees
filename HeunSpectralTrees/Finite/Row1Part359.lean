module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULLU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4c622c60631a70318d10c61630a630b18116b431c2d31a1ad0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6a63510c6a6311630b1a131858d0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUULULLU row1_ULUUUULLULUUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6e63132c6313631318990c6363189963181b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1cc632e7190c719638c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUULLUUU row1_ULUUUULLULUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2e63110c6311638c84c626311631b1c088631b1c4cb18d8c626426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUUULLUU row1_ULUUUULLULUUULLUL

end HeunSpectralTrees.Finite.High.Generated

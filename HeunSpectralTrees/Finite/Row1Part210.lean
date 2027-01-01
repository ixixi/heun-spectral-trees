module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c7022c4630262318110c60634263031a116b435a13581ad0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110e063026381163031813118c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULLLLUU row1_ULUUUULUUULLULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c7022c626238d10c60634263431a1171b8d31c2d8e16886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c6063027031811631b8d3181ac0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULLLLLU row1_ULUUUULUUULLULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLULLLLU row1_ULUUUULUUULLULLLLL

end HeunSpectralTrees.Finite.High.Generated

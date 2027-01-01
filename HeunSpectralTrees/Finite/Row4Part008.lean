module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c763a2c6263116d70863427438537b58c358c2135c218d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4ea2f631a631b85c2d10e63117b185318dc2d6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 2 row4_UUULLLULUUUUUU row4_UUULLLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6e6b2e27136318d31a990e636313996b853189ba18d09ac4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLLULUUUUU row4_UUULLLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUULUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac630c6363884e8743631b85ac22d63186b184263431a1b18dad6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUULUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ae84c636bc22d631a631b1a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row4_UUULLLULUUULUUU row4_UUULLLULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e14e171b18ca0d630a63cb18dae16506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row4_UUULLLULUUULUU row4_UUULLLULUUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4e26c63a63132e86342630b1a13634358c2131a18d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUULLL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c696d634a713c68b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row4_UUULLLULUUULLU row4_UUULLLULUUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row4_UUULLLULUUULU row4_UUULLLULUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLLULUUUU row4_UUULLLULUUUL

end HeunSpectralTrees.Finite.High.Generated

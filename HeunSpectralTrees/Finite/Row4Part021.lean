module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c614c7630a0e263102c631a6318507138816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c602e6063014c61630a0c63630b185a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c602e6063014c71630a0c6363030a631b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUULULLULU row4_UULUUULUULULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULULLUU row4_UULUUULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4d2c63127110c571d063816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLLLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4e22c60617030b8185a0c62a63b158ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac614c62a2c6162b630b185a631b818510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUULULLLLU row4_UULUUULUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULULLLU row4_UULUUULUULULLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULUULULLU row4_UULUUULUULULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c6263110c62711631318886d6a6b15063535a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac54c5630a0d62a62b1506e06342638132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUULLUUU row4_UULUUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c6a0e063426c627132d62a62b18507031a117138b189c4439c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULUULLUU row4_UULUUULUULLUL

end HeunSpectralTrees.Finite.High.Generated

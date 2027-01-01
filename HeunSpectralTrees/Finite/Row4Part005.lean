module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ed4d763a0c6630b1063432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c614d6363022c626311630a631385b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLUULLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c604d6a6c686342630b8532e717318870b18435a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c626c6263132c6163086b438194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row4_UUULLUULLUULLU row4_UUULLUULLUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUULLUULU row4_UUULLUULLUULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUULLUUU row4_UUULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ec61630c76b184c7630a62bb1d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLULLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c622e716c686341630b4c701630a63318b63831c0b185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac610c616e0701630b4e6310630b6b1843185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLUULLULLU row4_UUULLUULLULLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUULLULU row4_UUULLUULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLUULLUU row4_UUULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1cc620e63102c617388630b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLLLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18f2e06394c6373196b43818ca0e71631358886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLLLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2c614e716c61637431963431b1a18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLUULLLLU row4_UUULLUULLLLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUULLLU row4_UUULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLUULLU row4_UUULLUULLL

end HeunSpectralTrees.Finite.High.Generated

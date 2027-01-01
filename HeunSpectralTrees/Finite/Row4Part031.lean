module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLUUUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce2c6171a0d6a630b8d02c6263116b185b1858c2d06313188b58c2dac616816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLUUULU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c622c686301630b181c05a0c626311630b185b185c0c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLUUULL : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c61635a0c61630bad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLUUUL : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULLUUULLUUULU row4_UULUUULLUUULLUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLUUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUUULLUUUU row4_UULUUULLUUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLUUL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c616f37990d630b630b9c582d6313630b9c5873189b189ad4c12)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLUUULLUUU row4_UULUUULLUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLULUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c682c6863414c616358630b1ac1630b18c2c31858c560a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLULUL : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c602c6863414d6308630b18c2c1630b81c043185ac6160a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLULU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUUULLULUU row4_UULUUULLUUULLULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLULL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4c6263110d70a7131a982d631363131a9873189b189ad4c12)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLUUULLULU row4_UULUUULLUUULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLUUULLUU row4_UULUUULLUUULLUL

end HeunSpectralTrees.Finite.High.Generated

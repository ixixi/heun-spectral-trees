module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLUUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ae0f702d686b414d786b816bc35c0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLUUL : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ae0d702d706b414c61718630bc1630b8c3185e0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUUULLLUUU row4_UULUUULUUUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLUL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c620c6263102c626b5063135a816c626b1063031811631358831818c08b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULUUUULLLUU row4_UULUUULUUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLLUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac2f710e3706b814e2786381631b835c0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLLUL : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e0c63782d7070b814c61718630bc1630b8c3185e0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLLU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUUULLLLUU row4_UULUUULUUUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLLL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0c604c6063422c68634263431a116e0701630380a7031a1381c08b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULUUUULLLLU row4_UULUUULUUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUUUULLLU row4_UULUUULUUUULLLL

end HeunSpectralTrees.Finite.High.Generated

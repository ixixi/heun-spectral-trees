module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULULUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac0d604c6168630b426d686b02630b1843185c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULULUL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c686c606b832c6063817318398c40b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLUUULULUU row4_UULUUULLUUULULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULULLU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac0d604c6168630b426e1686b42630b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULULLL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0d706c6073832e7063117318831818c08b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLUUULULLU row4_UULUUULLUUULULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLUUULULU row4_UULUUULLUUULULL

end HeunSpectralTrees.Finite.High.Generated

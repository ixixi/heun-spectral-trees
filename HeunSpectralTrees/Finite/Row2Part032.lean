module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULULUU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c614c60634163431a0a6e06301703180a6b84385c60b58c21c2c630532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULULUL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0d706c607318832e707381631318831898d40b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUULULUU row2_UULUUULLUUULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULULLU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c614c60630163031a0a6e06301703180a634358c20b1a1ac610532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULULLL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0e706c627038132c62703811630318131818c08b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUULULLU row2_UULUUULLUUULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLUUULULU row2_UULUUULLUUULULL

end HeunSpectralTrees.Finite.High.Generated

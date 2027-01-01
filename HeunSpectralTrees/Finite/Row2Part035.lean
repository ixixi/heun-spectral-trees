module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULUUUU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2c610d63102c61630863139c416c616308630b1841630b1c43185ce20b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULUUUL : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0d63082e16308630b18416c686b1841630b18431858c20b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULUUU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUULULUUUU row2_UULUUULLUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULUULU : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c686c686b18434e3635863431c41a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULUULL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c6c6b0c6063434c60634363031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULUUL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUULULUULU row2_UULUUULLUULULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUULULUUU row2_UULUUULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULULU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c614e063016303180a6d630870b184263431c40b1a1ac610532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULULL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c634c7036381a2c61630a7030b181c0532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUULULULU row2_UULUUULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLUULULUU row2_UULUUULLUULULUL

end HeunSpectralTrees.Finite.High.Generated

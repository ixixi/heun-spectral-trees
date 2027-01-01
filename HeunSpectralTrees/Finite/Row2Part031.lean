module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUULUUU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e37190c6171b8c82c61631b18c873cb18d8c6414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUULUUL : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c610c6163082c616308630b1e414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUULUU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLUUULUULUUU row2_UULUUULLUUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUULUL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0c684d63086b18426c63086b184262b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUULUULUU row2_UULUUULLUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUULLU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac610d63082d630870b18414c6163808630b8dc641630b81c043185c6e320a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUULLL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c620c6a6b8506c6063426b84358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUULUULLU row2_UULUUULLUUULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUULUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUUULUULU row2_UULUUULLUUULUULL

end HeunSpectralTrees.Finite.High.Generated

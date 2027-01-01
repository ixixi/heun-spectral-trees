module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUUUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c622c6263116e1630b0e261631388b638b9c582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUUUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4c630a6e3631a0e362b62b18582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULLUULUULUUUUUU row2_UULLUULUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1e1638ca631b98c4ca42)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULUULUUUUU row2_UULLUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c71a63189a28c616308630b0b9c0436b031c5b1898c4cb1ad8c4c616422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULLUULUULUUUU row2_UULLUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUULUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18ac6162b0b0d63182c636319634380b1c418d0586b5b8185c0e22c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUULUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e32f110c6301638c84d6163831c0ca6314b81d05b8dc618c6c6b0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULUULUULUU row2_UULLUULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac2c57030b0c616b438886b0b81858c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac614e63120d70380a63185b858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULUULUULLU row2_UULLUULUULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULLUULUULUULU row2_UULLUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULLUULUULUUU row2_UULLUULUULUUL

end HeunSpectralTrees.Finite.High.Generated

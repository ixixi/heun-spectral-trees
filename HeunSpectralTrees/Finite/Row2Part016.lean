module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c634e22f631a63110c63631a7b18d1631b18d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c616c61630b4c6236303185a2c636319631b18ca631b158ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c462b4c63631a2c636230a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUULUULULU row2_UULUUULUULUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULUULUU row2_UULUUULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e2c5630a0c62a6311631b18d318c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e0614c61630a2c60630b6b43185a6381b1818c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac614c6a2c6370315a631b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUULUULLLU row2_UULUUULUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULUULLU row2_UULUUULUULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUULUULU row2_UULUUULUULUULL

end HeunSpectralTrees.Finite.High.Generated

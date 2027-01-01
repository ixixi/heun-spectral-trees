module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce20c702c62631d0738814c63026311631d318e8389c40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c602f7063194c6061630b185a0c6163b0a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUUULUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c60614c61630a0c62a631502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUUUUUULUU row2_UULUUULUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac54c617030a0e26318d02c61630a630380b1e18c0506b153185c0c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUUUUUULU row2_UULUUULUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUUUUU row2_UULUUULUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

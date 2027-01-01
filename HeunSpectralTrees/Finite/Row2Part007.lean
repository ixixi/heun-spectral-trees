module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c620c7022c63631a631b18d063d31e814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1cc0c632f7863194c606319730318ca0c6362b15a630b18d8502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c60614c6163030a0c7631a631b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUUUUULULU row2_UULUUULUUUUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUUULUU row2_UULUUULUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e0614c6a631b18d071318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e0614c687016bc31a0a0c5630a631b1858ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac614c617030a0c6263b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUUUUULLLU row2_UULUUULUUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUUULLU row2_UULUUULUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUUUUULU row2_UULUUULUUUUULL

end HeunSpectralTrees.Finite.High.Generated

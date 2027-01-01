module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c634c631a0e263102c63631a631b18d06318d3d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c632c6363194c606319730318ca0c60623630b185a631b158ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUUULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c6363194c6163030a0c63631a631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUULUUUULU row2_UULUUULUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULUUUUU row2_UULUUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c2c60614c62a711630b18d31e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e0794c5630a2c61630b630b185a630381b1858c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac614c6a2c63630b185a70318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUULUUULLU row2_UULUUULUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULUUULU row2_UULUUULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUULUUUU row2_UULUUULUULUUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c2c6063014c616230a2c616303180a630b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c60614c60630a2c61630a630b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULULULLUUUU row2_UULUUULULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLUULU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c6319638ca6c61630b42623180b118c0532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLUULL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e10c617084c4616303180a2e60730171b0389c0a6303180b9c1cc0516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULULLUULU row2_UULUUULULULLUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULULLUUU row2_UULUUULULULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac614c62a2c616297030b5a0a0c5630a63151630b184b81c058c2506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e07014c61630a2c6863016b18831c40a70380b1a18d0510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c61630a2e07016303180a7030b81c0510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULULULLULLU row2_UULUUULULULLULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULULLULU row2_UULUUULULULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULULLUU row2_UULUUULULULLUL

end HeunSpectralTrees.Finite.High.Generated

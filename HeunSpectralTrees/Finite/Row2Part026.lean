module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c62614e061630b180a0c6171308631380b1858a426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLLULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c6063014c62630a2c6163096310b184a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLLULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2e22c6163094c6163096b03184a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLLUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULULULLLULU row2_UULUUULULULLLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULULLLUU row2_UULUUULULULLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e2c563030a0d62862b1898426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c54c6a2c62701630b184a0d630a6351631388b81c058c2506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULULLLLU row2_UULUUULULULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULLL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULULLLU row2_UULUUULULULLLL

end HeunSpectralTrees.Finite.High.Generated

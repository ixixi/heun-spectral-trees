module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ac614c62a2e061634380a630b818510c5630a7030b1a1c0506353158c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULULLUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e0614c687016b18831c40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULULLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0e02c6863014e63106b8816313dc43898d40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULUULULLUU row2_UULUUULULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c2c607014d7106381713184358c40a0c617030a634380b5c418e0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULULUULULLU row2_UULUUULULUULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULUULULU row2_UULUUULULUULULL

end HeunSpectralTrees.Finite.High.Generated

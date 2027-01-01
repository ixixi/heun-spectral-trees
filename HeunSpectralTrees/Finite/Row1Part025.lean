module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUUULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨203125000,218750000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c626c622c6063036303190e710738363031819713839c1b1818c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUUULULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e26e27130e7073832c62a63536315318986313188389c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUUULULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,203125000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4e26c627130e7073832e0630a6315362b185318a98631318831898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUUULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,203125000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUUUULULLU row1_ULUUUULUUUUUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUUUULULU row1_ULUUUULUUUUUULULL

end HeunSpectralTrees.Finite.High.Generated

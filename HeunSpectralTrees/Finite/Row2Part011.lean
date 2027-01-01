module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLUUUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c2c687014d631863c1631b18c358c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLUUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18f0d63184c6063c22c637b88631b18c17b8b1858c2c318dad60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLUUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUULLUUUU row2_UULUUULUUUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLUULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0e02c6863014d631863c1631b18c3d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18d0d63184c6063c22c636b5871b18c1631431a0b18c218d05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUULLUULU row2_UULUUULUUUULLUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUUUULLUUU row2_UULUUULUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c2c607014d7106341631b184358c60a0c61630a70380b1a1c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c2c607014c71863417b18c358c60a0c61630a630380b1e18c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUUUULLULU row2_UULUUULUUUULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUUUULLUU row2_UULUUULUUUULLUL

end HeunSpectralTrees.Finite.High.Generated

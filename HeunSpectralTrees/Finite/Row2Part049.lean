module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLUUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c61630a2d6308630b18426303181b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c614c61630a2d686b42631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLUUUULLUUU row2_UULUULLUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ce0c622c61630a2d70863181a63035a1b181ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c622c61630a2c4622630318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLUUUULLULU row2_UULUULLUUUULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLUUUULLUU row2_UULUULLUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c614c62a2c60630271b18d10c61630a62b18516b4358c21318d8c606886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae14d630a2c60622630318110c61630a630b18516b8435c2135a1ac610886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLUUUULLLU row2_UULUULLUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLUUUULLU row2_UULUULLUUUULLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULLUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c61630a6d6070b70b885a0c63631a631b18d16313188b1c098c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULLUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c632e363194e70b631385a0e379631b8ca631b8cb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLUULLUU row0_ULUUUULUUULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULLLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c634e371a2c63631a631b18d10f71a7bd171b18d3dc6882)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULLLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee34c7a2e3631a7b8d10c617b0a7bcbde502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLUULLLU row0_ULUUUULUUULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLUULLU row0_ULUUUULUUULLUULLL

end HeunSpectralTrees.Finite.High.Generated

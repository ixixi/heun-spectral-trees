module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4c6a0c6a63506e710638132e271713887138b189c4363131883189cc2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c620e263106c6863432c6a7388730b89c437131883898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULULUUUU row1_ULUUUULUUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c62710c6271163138886c626311631318886318d3188b1e98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c634c71a2c71a63d10c63631a631b18d1631b18d3d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110f631a63d163d318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULULUULULU row1_ULUUUULUUULULUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULULUULUU row1_ULUUUULUUULULUULUL

end HeunSpectralTrees.Finite.High.Generated

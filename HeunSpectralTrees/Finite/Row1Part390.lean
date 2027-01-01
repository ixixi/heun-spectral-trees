module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c7a2f63a7b1d10e2711631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c7a2f631a7b18d10c62631d063131e816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨375000000,500000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULULUUULUUU row1_ULUUULULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUULUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨375000000,500000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110e27163138886e271163131888730b9c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULUUULUU row1_ULUUULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e22c6263110e710738816d630a713888730b9c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨375000000,500000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ce2e710c6173086c6a6b5062b18432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULUUULLU row1_ULUUULULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULULUUULU row1_ULUUULULUUULL

end HeunSpectralTrees.Finite.High.Generated

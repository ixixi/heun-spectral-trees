module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLUUUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c794f71971b8ca0e3719631b18ca631b18cb1c0d8e06506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLUUUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c614c61630a0c61630a63cbdc6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLUUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULULLUUUU row1_ULUUUULLUUUUULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLUULU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163884c7171b8c87b8cb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLUULL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ae10d7084c616308630b18426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULULLUULU row1_ULUUUULLUUUUULULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULULLUUU row1_ULUUUULLUUUUULULLUUL

end HeunSpectralTrees.Finite.High.Generated

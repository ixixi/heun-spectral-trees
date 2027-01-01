module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e3938d8c69a142)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUUULU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e06c63032e063437031a194f1b8d163035a1b1a1ac620d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c632c6363194e311631b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULULUUUULU row1_ULUUUULLUUUUULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULULUUUUU row1_ULUUUULLUUUUULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1f139e9a142)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f2c7190e37197318c84c63631971b1c4c8631b1ccb18dc4c606426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULULUUULU row1_ULUUUULLUUUUULULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULULUUUU row1_ULUUUULLUUUUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1f39b9c4d21428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLUUUUULULUUU row1_ULUUUULLUUUUULULUUL

end HeunSpectralTrees.Finite.High.Generated

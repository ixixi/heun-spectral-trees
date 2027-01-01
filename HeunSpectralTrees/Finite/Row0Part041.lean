module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUUUU : Verified 0 ⟨⟨956250000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c6c616308630b4c6370b1b858c2635a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUUUL : Verified 0 ⟨⟨937500000,956250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ee16308630b4c636b1b58c26318132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLULLUUUUU row0_UUULULLULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUULUU : Verified 0 ⟨⟨956250000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c607032c6170b630b85871388b89c4431858e2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUULUL : Verified 0 ⟨⟨937500000,956250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c60632e16b630b586388b9c4431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLULLUUULUU row0_UUULULLULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUULLUU : Verified 0 ⟨⟨956250000,975000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c614d630a0c711738886e17b18ca630b18d8c6506b18c653858c632832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUULLUL : Verified 0 ⟨⟨956250000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c606c6302638132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUULLU : Verified 0 ⟨⟨956250000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLULLUUULLUU row0_UUULULLULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUULLL : Verified 0 ⟨⟨937500000,956250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6c6863032c6163850630b1c4363185358e328358c29ac6394194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUULL : Verified 0 ⟨⟨937500000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLULLUUULLU row0_UUULULLULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLULLUUULU row0_UUULULLULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLULLUUUU row0_UUULULLULLUUUL

end HeunSpectralTrees.Finite.High.Generated

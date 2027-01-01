module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,109375000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c48c636311a71b1102d473024630b18431858c2131c658c42816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUULUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,109375000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c48c606b42638d02c462246b435c21351cc0816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUUUULUU row0_ULUUUULLULUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUULLUU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614d686b8420c61630a630b81c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUULLUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c61630a2d686b42630b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUULLU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUUUULLUU row0_ULUUUULLULUUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUULLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c614c6163022c606302630318110c61630a6303181163035a131a18c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULUUUUULLU row0_ULUUUULLULUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULUUUUULU row0_ULUUUULLULUUUUULL

end HeunSpectralTrees.Finite.High.Generated

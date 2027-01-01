module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c60630b4c563086303185a2c686b436b435a1a63435a1b1a1ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e07014d686b1422c61630863035a1a6b18431818c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUUUUUUUU row0_ULUUUULLULUUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c56c63034d686b422c630363181a63181b818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUUULL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c606b422d6863181a6b435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUUUUUULU row0_ULUUUULLULUUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULUUUUUUUU row0_ULUUUULLULUUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

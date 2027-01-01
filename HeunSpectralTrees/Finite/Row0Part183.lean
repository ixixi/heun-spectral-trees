module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c7022c606302630318110c60631a63031811631b18d31818c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c622c6263110c62631163131cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULUUULUUUU row0_ULUUUULLULUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c622c620e463138816c63116310723118c098c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULLULUUULUUU row0_ULUUUULLULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce22c6263110c626311631318886c626311631318886313188b1c098c604434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e2c7110c63117318884c626311631318886313188b1898e04426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULLULUUULULU row0_ULUUUULLULUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULUUULUU row0_ULUUUULLULUUULUL

end HeunSpectralTrees.Finite.High.Generated

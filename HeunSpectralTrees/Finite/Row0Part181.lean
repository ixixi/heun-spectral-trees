module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c604e063022c606b4263031a110c61630a63435a116b435c2135a1ad0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c622c63026b18110c61630a6b185163035a131858c2886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUUULUUU row0_ULUUUULLULUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c702631510d630a63151630b18531818c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c6263116315318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUUULULU row0_ULUUUULLULUUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULUUUULUU row0_ULUUUULLULUUUULUL

end HeunSpectralTrees.Finite.High.Generated

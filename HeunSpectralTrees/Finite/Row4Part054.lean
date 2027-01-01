module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c8c71686e16a630630b185358832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac4d0e170a63106c61630a6b50630b1853185c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULLUUUULUU row4_UULUULLUUUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c622c6263116c6316313188b0c562a631318886313188b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18cc622c6170a0d6a630b18502c61630a6380b1850630b18531858c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULLUUUULLU row4_UULUULLUUUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLUUUULU row4_UULUULLUUUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614e061630a0c6263630b502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae0f6382c6063014c61630a6e63063b1c16303180a630b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c682c616c606301630b4d686b81630b6303180b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLUULUULU row3_UUULLUULUULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUULUUU row3_UUULLUULUUL

end HeunSpectralTrees.Finite.High.Generated

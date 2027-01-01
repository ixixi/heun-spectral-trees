module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce0e702c6063014c6263106313188163131831898c0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e602e463131816e1606318980b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row4_UULUULLUUULUU row4_UULUULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c620c6263102c6260631318414c62631073188163131883898c40a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac0e702c463414e7073816b435c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULLUUULLU row4_UULUULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLUUULU row4_UULUULLUUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c0d6a6b102c4738b1814d6a6b10631318816b5318831898c40a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c626302c73014c6263106313188163343189c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLUUULUU row3_UULUULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUULLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d620c626b502c616310631358814c626b50713188163135a831898c40a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc60e63102c60731814e2631073188163131883898c40a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLUUULLU row3_UULUULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLUUULU row3_UULUULLUUULL

end HeunSpectralTrees.Finite.High.Generated

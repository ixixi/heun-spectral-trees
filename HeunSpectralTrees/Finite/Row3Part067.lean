module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUUUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc620c702c6263507318814e63106381631358a835c40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUUUL : Verified 3 ⟨⟨954545454,988636363⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c2c687014e061638380a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLLUUUUU row3_UULUULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUULUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c627110c626b1502e27163131888738b1898c4414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUULUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4d6a0c6263502c61738863135a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUULU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLLUUULUU row3_UULUULLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUULL : Verified 3 ⟨⟨954545454,988636363⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c682d63086b18814d71062b1842634358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLLUUULU row3_UULUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULLLUUUU row3_UULUULLLUUUL

end HeunSpectralTrees.Finite.High.Generated

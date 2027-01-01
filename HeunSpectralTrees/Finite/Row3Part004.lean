module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2d4c61630a0c7630270b1b18102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLULU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c602c616d68630b4c631731886b843630b1843181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLULL : Verified 3 ⟨⟨954545454,988636363⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616d6870b4c61638870b18426b4318132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row3_UUULLUUULLULU row3_UUULLUUULLULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUUULLUU row3_UUULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c614e1636380a0e16370b1a638b85b1858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c702c616e16388630b4d707318817031c0b73188b98c443818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2d6c6170b4e26341630b7031c0b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row3_UUULLUUULLLLU row3_UUULLUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUUULLLU row3_UUULLUUULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row3_UUULLUUULLU row3_UUULLUUULLL

end HeunSpectralTrees.Finite.High.Generated

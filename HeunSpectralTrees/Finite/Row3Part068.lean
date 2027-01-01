module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUULUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc620e63102c616308631318814d710638171318839c40a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUULUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d0c682c6063814c7063416b831c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUULU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLLUULUU row3_UULUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUULL : Verified 3 ⟨⟨954545454,988636363⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e02e07014e070163431a0a6c6170380a7030b1a1c0532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLLUULU row3_UULUULLLUULL

end HeunSpectralTrees.Finite.High.Generated

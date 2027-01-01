module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLULUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6b7982c71b8c14e170870b84270b1c5b1858c622c3858e2dc2c6316116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLULUL : Verified 3 ⟨⟨954545454,988636363⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c7032c70b8c14e631073842634358c21b1c5c2c616116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLULU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLLULUU row3_UULUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c622c63318810)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULLLULU row3_UULUULLLULL

end HeunSpectralTrees.Finite.High.Generated

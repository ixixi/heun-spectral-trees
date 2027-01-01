module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac614e061634380a0e262b1502c62a630b818507318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c70c762b1584c7631c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULUULLU row3_UULUULUULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e02c6363014e063639631b1ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0e06c60632c6063036303194d6863036b4318196303181b1818ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULULUUUU row3_UULUULULUUUL

end HeunSpectralTrees.Finite.High.Generated

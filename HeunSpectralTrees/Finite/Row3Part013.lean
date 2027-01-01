module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x18f004)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c70c772b184e22c563430a63130b9a1850638130b158c0a83738838194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUUULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e04ae3a63153a987814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUUUL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUUUULU row3_UULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUUUUU row3_UULUUUUUL

end HeunSpectralTrees.Finite.High.Generated

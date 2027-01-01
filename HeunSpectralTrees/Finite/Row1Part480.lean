module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULLU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c602e214c63137131c09979b9c0c44c8719b198c0c604cb8d8c626422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18e602c63014c62638d163138dc688638138dc68b18c4d8c4c7026422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLULULLU row1_ULUULLULULLL

end HeunSpectralTrees.Finite.High.Generated

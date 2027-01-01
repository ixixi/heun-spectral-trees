module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLULU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x188e3702e471b8814c736389a46313189b98c4c3189ae14dcc626116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLULLU : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc626e63130c626313631318982c62630b631318586313189b1898d4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLULLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6e30c6363182e3718631b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULULLULLU row0_ULUUUULLULULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULULLULU row0_ULUUUULLULULLULL

end HeunSpectralTrees.Finite.High.Generated

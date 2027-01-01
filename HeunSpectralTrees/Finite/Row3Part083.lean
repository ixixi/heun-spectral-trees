module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLULU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f2eb5878c3c2194ebca753596f556)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLULLU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨0,250000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 11) (bits := 0x1f2d6b2f02783d4196318e1408b1858ac56ab08b6b5bcbd85a5bd58ade590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLULLL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨0,250000000⟩,⟨0,125000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1fe500d6b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLULL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨0,250000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULLULLU row3_UULLULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨0,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULLULU row3_UULLULL

set_option maxHeartbeats 20000000 in
theorem row3_UULLL : Verified 3 ⟨⟨818181818,954545454⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1d2f13dc2c8785ac31d8594d76b1dae43585a6ab2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_ULU : Verified 3 ⟨⟨545454545,818181818⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 13) (bits := 0x1d0c71ca70c71c170b63b81dcb58e029ade2d7ca0c7016d6427130b0c6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_ULL : Verified 3 ⟨⟨545454545,818181818⟩,⟨0,500000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1f90c7b97cbf909c6d6c56431dac794c5618aca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UL : Verified 3 ⟨⟨545454545,818181818⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row3_ULU row3_ULL

set_option maxHeartbeats 20000000 in
theorem row3_L : Verified 3 ⟨⟨0,545454545⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18f8400)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

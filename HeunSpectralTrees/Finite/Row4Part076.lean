module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLULU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f2eb58718c3c2194fbca7853596f556)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLULLUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c634c632f61796f562b796)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLULLUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,125000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18f084e3630b8a982e170171c40b158c6160a7b0b5858c56f2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLULLUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULLULLUUU row4_UULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLULLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,250000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 4) (bits := 0x1af2d6b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLULLU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULLULLUU row4_UULLULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLULLL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨0,250000000⟩,⟨0,125000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x1f90d6b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLULL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨0,250000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULLULLU row4_UULLULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨0,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULLULU row4_UULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULLL : Verified 4 ⟨⟨796875000,929687500⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1d2f97131c2cb85adaac84d76b1dae43585a6ab2)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

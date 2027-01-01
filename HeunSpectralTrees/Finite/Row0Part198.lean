module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e27110c616308630b18434d686b18436b18431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6e710c6063432e271963138c86b4358c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULLULLUU row0_ULUUUULLULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e32c56302638194c702631963435a13898c4ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLULLU row0_ULUUUULLULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLULUU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac0e3604e631363504e2463d3188163123898c4dcf40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLULUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c46b026c46226310b188534)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLLULUU row0_ULUUUULLULLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨62500000,78125000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULLULLLULU row0_ULUUUULLULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULLLUU row0_ULUUUULLULLLUL

end HeunSpectralTrees.Finite.High.Generated

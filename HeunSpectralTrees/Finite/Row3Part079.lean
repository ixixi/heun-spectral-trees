module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULLUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨31250000,62500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c4e371a2c6263181b18c0d10e313c5c429940)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULLUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨31250000,62500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1f90e1631c4c84f85b18c4d140)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨31250000,62500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULLUULUULLUU row3_UULLUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULLL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,31250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x1c4e148)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUULUULLU row3_UULLUULUULLL

end HeunSpectralTrees.Finite.High.Generated

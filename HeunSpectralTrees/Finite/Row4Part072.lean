module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULLUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1e16c638b2e30b631c594c627318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULLUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨31250000,62500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e371a2c7036318c41963a1b18e10ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULLUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨31250000,62500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULLUULUULLUUU row4_UULLUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULLUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,31250000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c731a807188a02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,62500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULUULLUU row4_UULLUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULLLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨31250000,62500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c694d62b0b63188318e0ca0e1687238da0b79b18c4cb1c6420)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULLLL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,31250000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x188d6310635202)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULLL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,62500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULUULLLU row4_UULLUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULLUULUULLU row4_UULLUULUULLL

end HeunSpectralTrees.Finite.High.Generated

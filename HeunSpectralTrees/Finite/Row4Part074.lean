module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULLUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1d4c61630a0eb713a982e16870b0270318131818c2e10990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULLUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1e20c7032e607039c190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULLUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULLUULULLUUU row4_UULLUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULLUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,62500000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c62718982c639190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULULLUU row4_UULLUULULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULLL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,125000000⟩,⟨250000000,375000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4f532c63039110c6163131c68871318cb81ae109ec634432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row4_UULLUULULLU row4_UULLUULULLL

end HeunSpectralTrees.Finite.High.Generated

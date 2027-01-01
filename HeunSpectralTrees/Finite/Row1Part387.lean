module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4c2c63027110e0631c2638117b143185ec213818d0884d6287130b189c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e2610c6263963181318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULULLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e22e06342638110c686b18c263181163b18c318dee2131a1ec70884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULUULULLU row1_ULUUULUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULUULULU row1_ULUUULUULULL

end HeunSpectralTrees.Finite.High.Generated

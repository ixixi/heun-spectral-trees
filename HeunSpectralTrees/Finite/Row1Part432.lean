module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d682c636b414c6b016318ca0c636319631b18c8631b18cb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614e720c61630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULULLUUU row1_ULUUULLULULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e22f110c6063016318084c6171308631b88b18dc6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c2c0c61704d6308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULULLULU row1_ULUUULLULULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULULLUU row1_ULUUULLULULLUL

end HeunSpectralTrees.Finite.High.Generated

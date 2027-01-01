module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLLUUUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c614c616380a0c6b63185a63185b1818c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLLUUUL : Verified 1 ⟨⟨911458333,947916666⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e1630a0d631a631b1c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLLUUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLLLUUUU row1_ULUULULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLLUUL : Verified 1 ⟨⟨875000000,911458333⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e20e63102c6263810638d38d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLLUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLLLUUU row1_ULUULULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLLUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e0738822c60630271318831898e22110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLLU : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULULLLLUU row1_ULUULULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1d4d63a0a0c6380a638cb5c41c4c70a0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLLLU row1_ULUULULLLLL

end HeunSpectralTrees.Finite.High.Generated

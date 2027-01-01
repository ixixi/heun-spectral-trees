module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLUUUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6f2e070363194e070363196b8831c41b181c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLUUULU : Verified 1 ⟨⟨911458333,947916666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d631a0c636b582c63631a635bde5071389b1898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLUUULL : Verified 1 ⟨⟨875000000,911458333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e30c782c6a6b18d0631b1ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLUUUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLLLUUULU row1_ULUULLLLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLUUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLLLUUUU row1_ULUULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLUUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c614c5638c31a0a0e863bde422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLLLUUU row1_ULUULLLLUUL

end HeunSpectralTrees.Finite.High.Generated

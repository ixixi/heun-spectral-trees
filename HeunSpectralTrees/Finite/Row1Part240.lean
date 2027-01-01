module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4c562a0c57030a7030b1a18504e710635358a822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c54c5630a0e263102c617030a7030b1a18c65063153158c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULLULU row1_ULUUUULUULLULL

end HeunSpectralTrees.Finite.High.Generated

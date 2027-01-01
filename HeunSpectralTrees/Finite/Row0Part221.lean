module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c56c61630b0c61630b7030b18584c56308630b184263143158c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c56b0c616b630b18584c6a63185063131a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULUULUULU row0_ULUUULULUULUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨343750000,375000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c7614c761630318ca0c61630a630b818506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,343750000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c60630163030b4c606301630380b6303180b1818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULUULUUUUU row0_ULUUULULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULUUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a6c61630a630b18530c61630a630b18506b18531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULUULUUUU row0_ULUUULULUULUUUL

end HeunSpectralTrees.Finite.High.Generated

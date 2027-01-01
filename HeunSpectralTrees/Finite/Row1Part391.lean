module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c5630a0c62a6b18506c626315063131a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULUUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e26c6263130e6310738832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULUULUUUU row1_ULUUULULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4f63a0c7063032e07036303181a6381318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULULUULUUU row1_ULUUULULUULUUL

end HeunSpectralTrees.Finite.High.Generated

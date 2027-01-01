module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c0e1604c61630a630b18502e1718638cb8426313188bdc698f4416)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e27110c626311631318886d6a6b1506b1531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULULLULLUU row0_ULUUUULULULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d604d6a6b18502e16070bc26b18531858c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d6a0d6a6b18506c60634263435a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULULLULLLU row0_ULUUUULULULLULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULLULLU row0_ULUUUULULULLULLL

end HeunSpectralTrees.Finite.High.Generated

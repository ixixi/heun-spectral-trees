module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULUUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨148437500,156250000⟩,⟨968750000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c5630a0c630263502c686b42630b185063031a13158c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULUUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨148437500,156250000⟩,⟨937500000,968750000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c620c6263102e0630263150631318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULULUUUUU row1_ULUUUULUUUULULULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULUUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce26c732c626313631318990c626313713189963813818c09b1898e04c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULULUUUU row1_ULUUUULUUUULULULULUUUL

end HeunSpectralTrees.Finite.High.Generated

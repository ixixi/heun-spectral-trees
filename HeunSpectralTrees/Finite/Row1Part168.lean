module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLUULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e07034c63631a2c60630363431a1a6381b818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634f7a2c6370381a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLLUULU row1_ULUUUULUUUULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2c627110c6271163d318884c6271631318886313188b8d8c698f4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173084c617308630b89c426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLLULUUUU row1_ULUUUULUUUULLLLULUUUL

end HeunSpectralTrees.Finite.High.Generated

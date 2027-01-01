module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684d686b426d686b426b1843858c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c686b426d686b426b435c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨101562500,109375000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUULUUUUUU row1_ULUUUULLULUUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨101562500,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e063026c62630318130c6263031813638131818c0984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨101562500,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUULUUUUU row1_ULUUUULLULUUULUUUUL

end HeunSpectralTrees.Finite.High.Generated

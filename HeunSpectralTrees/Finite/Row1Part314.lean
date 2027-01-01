module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620d6a6b506c626b5070b8531858c2830)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c6863426c6063026b8435c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULULLULU row1_ULUUUULLUUUUULULLULL

end HeunSpectralTrees.Finite.High.Generated

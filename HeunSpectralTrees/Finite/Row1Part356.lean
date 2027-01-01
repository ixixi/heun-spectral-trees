module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604c6063026c6063026b435a130c60630263435a1363135a835a9ae14184)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUULL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c62638130c6263136b43898c4184)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUULUUULU row1_ULUUUULLULUUULUUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c4622c46226b0358116c7173188b0c6263116231131818c08b70b98c4584)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

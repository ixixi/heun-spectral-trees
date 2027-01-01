module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef4c7631a0c6373182c636b186b1b15ac270318131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c784e0632f7863b18c263b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULUULUULUU row1_ULUUULUULUULUL

end HeunSpectralTrees.Finite.High.Generated

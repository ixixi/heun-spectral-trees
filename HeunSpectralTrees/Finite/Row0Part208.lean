module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0f6384c7631a2c630263116f6318631b58c2631b818d16343d8e1318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac7614c76163c31ca0e261638138886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUULLUU row0_ULUUULUUULLUL

end HeunSpectralTrees.Finite.High.Generated

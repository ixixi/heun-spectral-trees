module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac614c61630a0c61630a63d31e884c61630a630bd85063d3188bdc69ef4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLULUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d62a0d6a6b1506c5630a630b1850631388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLLULUU row0_ULUUUULUUULLLULUL

end HeunSpectralTrees.Finite.High.Generated

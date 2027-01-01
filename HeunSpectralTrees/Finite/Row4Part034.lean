module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 17) (bits := 0x1f9c70a6e71c0b898e263a506534d0a142)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

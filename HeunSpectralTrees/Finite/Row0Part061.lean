module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c72e06363194e06363196303181b18ca0c6163b0a63b0b18de502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63710c6379631b1c84d63863b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULLUULLLU row0_ULUUUUULLUULLLL

end HeunSpectralTrees.Finite.High.Generated

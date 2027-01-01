module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c616d630b0c630b6b18584c68630b18436b431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c6b0c6b63584c606b43630358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULLUULU row1_ULUUULLUUUULLUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a6c626b530e2631063131a832c62635363131a98631318831898c4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae34e3631a0c62638132e36308631b8c2631318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULUULUUUUU row1_ULUUULLULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686e063132c606b43631318990c606b8363035a1963035a1b181ad0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULUULUUUU row1_ULUUULLULUULUUUL

end HeunSpectralTrees.Finite.High.Generated

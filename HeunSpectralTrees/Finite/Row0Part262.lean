module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLUUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20d7102c62635071318816c626310631318816b535a831a9ad40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c70263116c7026381163031a13818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUULLLUUU row0_ULUUULLUUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae10c6173886d71063131a832c62631318816231135a9ad40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6263106d6871318832c627388163113189ad40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUULLLULU row0_ULUUULLUUULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUULLLUU row0_ULUUULLUUULLLUL

end HeunSpectralTrees.Finite.High.Generated

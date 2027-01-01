module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce20c6263106d7071318832e26310631318837318831898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d7106c686b832d6871318836b439c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUULUUUU row0_ULUUULLUUUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616c61630b0e6310631318832e16308630b1843631318831858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac626d63130d6871318832d630b6b18586b431898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUULUULU row0_ULUUULLUUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUUUULUUU row0_ULUUULLUUUUULUUL

end HeunSpectralTrees.Finite.High.Generated

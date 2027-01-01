module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c626399630b9c584c636319639b18c8631b18cb1cd8e6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710e716318584c6b6b1858635b58c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUUULLUUUU row0_ULUUULLUUUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLUULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c626319631318c84d630b631b18c8631b18cb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLUULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d6c6b0c6b63582c6b6388635b1ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUUULLUULU row0_ULUUULLUUUULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUULLUUU row0_ULUUULLUUUULLUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0e27106c606b432e710631318836b439c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d706c6063032d68713188363435a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUUULUUUU row1_ULUUULLUUUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4d0c6163086e628631318432e168638b1843630b18439858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac620c6163506d6871318832c616308730b9c437131883189cc2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUUULUULU row1_ULUUULLUUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUUULUUU row1_ULUUULLUUUUULUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c632c60631363190c6063436381963035a1b1818c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0e27106c6063132d68631318836b4389c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d706c6063432d68713188363435c194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUUULULLU row1_ULUUULLUUUUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUUULULU row1_ULUUULLUUUUULULL

end HeunSpectralTrees.Finite.High.Generated

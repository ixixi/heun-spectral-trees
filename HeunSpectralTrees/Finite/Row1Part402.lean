module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c626c632c626313738990c686b8370318196b831c09b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c6a0d6a6b1506e2631071318832c6a63506b1535a83631318831898d4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,812500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620c6263106d6863132c62631063531a836381318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUUUUULLU row1_ULUUULLUUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUUUUULU row1_ULUUULLUUUUUUULL

end HeunSpectralTrees.Finite.High.Generated

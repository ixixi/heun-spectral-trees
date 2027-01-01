module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨812500000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae0e7106c6863432c62631063131883738839c4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,812500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c626c6263132e71063813631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUUUUULUU row0_ULUUULLUUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUULLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c6b4c6b635a0e26313631318982c6a6b536b5358a9863131a9b1a9ad4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e34c63631a0d70738832c62631363131a98713189b1898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUUUULLU row0_ULUUULLUUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUUUUUULU row0_ULUUULLUUUUUUULL

end HeunSpectralTrees.Finite.High.Generated

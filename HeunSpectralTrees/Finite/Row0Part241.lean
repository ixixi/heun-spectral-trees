module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e2710c626311631318886e717138b738b1898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUULUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e2716e716313188b0c6a6b536b5358a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUUUUUULUU row0_ULUUULLUUUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e716e717138b0c62730b730b9c582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e616c61738b0c62631363131a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUUUUUULLU row0_ULUUULLUUUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUUUUULU row0_ULUUULLUUUUUUUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c606e063032c606343630318194c606b436303181963435a1b181ad0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULLULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d6b0c686b432c6b6b185863435c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULLULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c6b0c6063432c6b635863035a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUULLULU row0_ULUUULLUUUUULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUUUULLUU row0_ULUUULLUUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e0630363190c70363196303181b1818c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c606c7032c60630370318194c60634363031819635b1ac31818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUUUULLLU row0_ULUUULLUUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUUULLU row0_ULUUULLUUUUULLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULLUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1a8c62686c61708738b9c432c470b03630b1883198c458e2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULLULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨812500000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e2e10c6263117318886e7173886313188b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULLULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨750000000,812500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c710c6263117318886c6171388b738b89c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUULULLULU row1_ULUUULLUUUULULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULULLUU row1_ULUUULLUUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188e1686c630b6b18582c4633036b431858c2194e36235a1971b11c2c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLUUUULULLU row1_ULUUULLUUUULULLL

end HeunSpectralTrees.Finite.High.Generated

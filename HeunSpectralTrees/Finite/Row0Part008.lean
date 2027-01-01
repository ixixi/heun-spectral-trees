module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c6c634c63631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c6c6063034c6063026318132c607036b43181a6303181b5a18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULUULLUUUU row0_UUULUULULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec634c7631a2c63631a631b818d10c63a631d1631d318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULUULLUUU row0_UUULUULULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c6c634c63631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c6063034c636303181a2c60636343181a63031b1a18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULUULLULUU row0_UUULUULULUULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ec634f631a2c7631a63b18d10c62631d163181318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULUULLULU row0_UUULUULULUULLULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULUULLUU row0_UUULUULULUULLUL

end HeunSpectralTrees.Finite.High.Generated

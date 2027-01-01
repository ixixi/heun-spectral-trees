module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLUUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c634c630263132c63631a631b1818d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c604c63026c63026318132c630263181363181318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULUULLLUUU row0_UUULUULULUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e26e27132f631a7138990c63a631d1631d318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULUULLLUU row0_UUULUULULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c6c634c63631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c63034c63026318132c63703181a631b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULUULLLLUU row0_UUULUULULUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e34c631a2c631a6318d10c626311631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULUULLLLU row0_UUULUULULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULUULLLU row0_UUULUULULUULLLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e22e263110c6163086c62631163131888630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e22e27110c6163086c62631163131888630b98434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULUULUUU row0_UUULUULULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4e22e27110c6163086c6263181163131888630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e22e27110c6163086c62631163131888630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULUULULU row0_UUULUULULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULUULUU row0_UUULUULULUULUL

end HeunSpectralTrees.Finite.High.Generated

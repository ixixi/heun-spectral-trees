module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c6c60634c60630263132c606363031a63031b1818d10e261713086)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec634c62732c77031a63b18d10c6173086)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULUUUUU row0_UUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨187500000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x18c4c622c6263110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨125000000,187500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0c6d636b184c60636b431a2d68636b1b984263031b5a18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULUUULUU row0_UUULUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ee0634c7631a2c6363031a63b1818d10e27163138886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULUUULU row0_UUULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULUUUU row0_UUULUULUUUL

end HeunSpectralTrees.Finite.High.Generated

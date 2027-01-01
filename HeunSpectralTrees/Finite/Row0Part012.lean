module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c632c6363190d6063734311963031b5a18c84c6163086303180b188426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec632c76390c60636303197131b1898c84c6163086310b18426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULLUUUUU row0_UUULUULULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUULUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨93750000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c763194c6163031ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,93750000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c632e2710630371388318194c63631971383181b89c418c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLUUULUU row0_UUULUULULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨93750000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c610c606301630318084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨62500000,93750000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c632c763190d68630371383181963031b5a188c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLUUULLU row0_UUULUULULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULLUUULU row0_UUULUULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLUUUU row0_UUULUULULLUUUL

end HeunSpectralTrees.Finite.High.Generated

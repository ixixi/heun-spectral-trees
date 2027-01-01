module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c636319631b18ca0c636319631b18ca631b18cb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e32c607194c6071963038ca0c630b6b185a6b185b58c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLULUUUUU row0_ULUUULLLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32c6363194c636319631b18ca0d6b630b185a62b185b18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61638ca0c63635a635b18c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLULUUULU row0_ULUUULLLULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLULUUUU row0_ULUUULLLULUUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e06c6063034c637031a2c6063036b435a1a7031b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c636394c6363970381b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULUULUUUUU row0_ULULUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2f614f61631bca0c63631a7b18d1631b81c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULUULUUUU row0_ULULUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c632c6063037038194c60630370381963031a1b1818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c6363194c6363196381b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULUULUULUU row0_ULULUULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6f794f79631bca0c636319631b18ca631b18cb81c0d8c6504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULUULUULU row0_ULULUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULUULUUU row0_ULULUULUULUUL

end HeunSpectralTrees.Finite.High.Generated

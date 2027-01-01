module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c60630363194c60630363196303181b181c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c70363194c70363196303181b818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLUUUUUUUU row0_ULUUULLLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c6363194c636319631b18ca0c6361631b18ca631b1cb18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUUUUUUU row0_ULUUULLLUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

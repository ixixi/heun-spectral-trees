module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c72e7863194e6386319631b18c318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e070363194e070363196303181b818ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULLUUUUU row0_ULUUUULUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63790c6379631b18c84c6163b08631b0b18d8e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLUUUU row0_ULUUUULUULLUUUL

end HeunSpectralTrees.Finite.High.Generated

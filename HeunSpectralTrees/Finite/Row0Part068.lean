module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2f614f617b0a0d6b713982f7a731963b18d39cc8631389b1858c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac74c7630a0c636b182c6363963d318c86b1b9ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUULUUUU row0_ULUUUULUUUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604c622c6a6b50713194c686bc2631d17b18d3158c2831818d08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUULUUU row0_ULUUUULUUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec634f7a2c63631a7b18d10c63631a63b18d1631b181c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622f7a63d10f63a63d1631b18d3de884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUULULUUU row0_ULUUUULUUUUULULUUL

end HeunSpectralTrees.Finite.High.Generated

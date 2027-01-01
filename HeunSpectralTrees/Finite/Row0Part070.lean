module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULLUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634f631a2c6370381a631b18d10f617b0a7bcb18de502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULLUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63794c6379631b1ca0c56308630bd8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUULULLUU row0_ULUUUULUUUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac614c617b0a0d686b1422f7a63117b18d3de8863b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUULULLU row0_ULUUUULUUUUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec630c632c636b1863194c636b50703196b5b18dc431d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c2c626390d6863963b188318c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUULLUU row0_ULUUUULUUUUULLUL

end HeunSpectralTrees.Finite.High.Generated

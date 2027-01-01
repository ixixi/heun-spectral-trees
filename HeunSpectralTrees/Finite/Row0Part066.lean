module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULLUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634f63a2c6370381a631b18d10c7a63117bd318882)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULLUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2f614c6379631bca0d62862b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUUUULLUU row0_ULUUUULUUUUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac54c61630a0c686b422c7a63117b18d31e886b153158a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUUUULLU row0_ULUUUULUUUUUUULLL

end HeunSpectralTrees.Finite.High.Generated

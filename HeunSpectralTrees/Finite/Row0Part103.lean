module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULLUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634f631a2c636381a631b18d10f617bca7bcb18de502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULLUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2e3794c6379631b18ca0c617b087b0bde422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULUUULLUU row0_ULUUUULUUULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c617b0a0d6387b18422f617bca7bcb18de50631b1853185ec2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULUUULLU row0_ULUUUULUUULUUULLL

end HeunSpectralTrees.Finite.High.Generated

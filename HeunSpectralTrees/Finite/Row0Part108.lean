module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20d7106c6863032e2713631318986b835a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d0c686e07032d686b43630318194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULULLUUU row0_ULUUUULUUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce6c732e71373990c61630b730b98582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLULUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2f614f7a63990c626313631318982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULULLULUU row0_ULUUUULUUULULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c616c63631a0d6b738982c61630b639b18c871389b1858c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULULLULU row0_ULUUUULUUULULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULULLUU row0_ULUUUULUUULULLUL

end HeunSpectralTrees.Finite.High.Generated

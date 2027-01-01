module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e2c627110c6263117bd318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLLUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622f7a63d10f631a7bd1631b18d3d8e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUUUULLLUUU row0_ULUUUULUUUUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e2c6263110c6263117bd318884c6a6b5063b8b189e422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUULLLUU row0_ULUUUULUUUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d62a0c6063422c5630a63131888635358e814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a0c7022d6a6b150631318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUULLLLU row0_ULUUUULUUUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUULLLU row0_ULUUUULUUUUULLLL

end HeunSpectralTrees.Finite.High.Generated

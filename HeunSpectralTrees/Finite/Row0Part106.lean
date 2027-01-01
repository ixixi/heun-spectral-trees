module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUULUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨203125000,218750000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e22c6263116c6263116313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUULUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c70263110c7026311630318131c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULULUULUUU row0_ULUUUULUUULULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUULUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634c63631a2c636381a631b18d10d6a7138b62b18531898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULULUULUU row0_ULUUUULUUULULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c626e7132c626313631318990e71738b7138b189c582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee34e732e3631a7b8d10c6a63536b535a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULULUULLU row0_ULUUUULUUULULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULULUULU row0_ULUUUULUUULULUULL

end HeunSpectralTrees.Finite.High.Generated

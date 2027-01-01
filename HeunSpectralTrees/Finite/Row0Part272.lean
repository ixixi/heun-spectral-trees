module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0e0711630318c8630318cb1a18c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c620e07016318086c617086303180b18c0434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUULLLLUU row0_ULUUULLUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac0d704c686b18422c61708630b1c44262b1843185c4e22116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULLLLU row0_ULUUULLUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨62500000,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLULUUU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c626c6334c4631383623189c1a623113c5c1e2e09a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLULUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e4c636389a6f71a73189b89cd0d34)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLULUU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLULLULUUU row0_ULUUULLULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLULUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨93750000,109375000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨93750000,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLULLULUU row0_ULUUULLULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨62500000,93750000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨62500000,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLULLULU row0_ULUUULLULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨62500000,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLULLUU row0_ULUUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLULLU row0_ULUUULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLULU row0_ULUUULLULL

end HeunSpectralTrees.Finite.High.Generated

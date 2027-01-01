module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634e3631a2c626313631b18d10c626313631318996313189b189c0e04c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c713638d10c636399639b18c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUUULUUU row1_ULUUUULLULUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULULU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c71a638d10c71a63d1713189b8dc6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ce22c6263110c626319631318c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUUULULU row1_ULUUUULLULUUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUUUULUU row1_ULUUUULLULUUUULUL

end HeunSpectralTrees.Finite.High.Generated

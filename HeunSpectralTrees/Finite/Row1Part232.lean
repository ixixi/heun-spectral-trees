module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c6263132e0630263031a13638131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634f631a2c6370381a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLUUUUUU row1_ULUUUULUULULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132c702703181363131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUUULL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6c634e7132c63631a631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLUUUULU row1_ULUUUULUULULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULULLUUUUU row1_ULUUUULUULULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUULU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce6c632e2631373990f7a6319631b18d389c4c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c622f7a63190c6263117bd31e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLUUULU row1_ULUUUULUULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULLUUUU row1_ULUUUULUULULLUUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1c631163138da1c6d08b63188b91c6d0e37845a28)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUULUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨46875000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c622c62631071b8c38dc6116c607381631318838dc69c6e340b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUULUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,46875000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c73816e26318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLLLUULUU row1_ULUUUULLLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨46875000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c42c614c6071b8c163038dc60a6c61630a630318138dc61c6e308b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,46875000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e6e63132e6318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLLLUULLU row1_ULUUUULLLLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLLLUULU row1_ULUUUULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLLLUUU row1_ULUUUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1e170a428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLLLUU row1_ULUUUULLLLUL

end HeunSpectralTrees.Finite.High.Generated

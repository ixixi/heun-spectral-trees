module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c684d62a631d3884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ae054e2616b8830a0c686b1426381171398439858ad6131a1ac630884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULUUUUU row1_ULUUUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c6284c562a62b1818504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUULLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d63084f63422c57308730b158ac26343d8c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUULLL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae0614c68616b88380a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULUUULLU row1_ULUUUULUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULUUULU row1_ULUUUULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULUUUU row1_ULUUUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e0e263504c6871318826)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d62a0c5630a63181318884c626315063138b1c09c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULUULU row1_ULUUUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULUUU row1_ULUUUULUULUUL

end HeunSpectralTrees.Finite.High.Generated

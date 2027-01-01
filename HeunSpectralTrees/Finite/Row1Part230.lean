module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce6c632e271373990e271373996313189b189c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUULUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce6c622e271373990e271373996313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULULUULUUU row1_ULUUUULUULULUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c627110c63711639b18c84e61631b1c8631bcb98d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULUULUU row1_ULUUUULUULULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUULLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e2710e61713886c6271739b188863138b1e98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac620d7106c617308630b98434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULUULLU row1_ULUUUULUULULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,171875000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULUULU row1_ULUUUULUULULUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e363184c63631a2c63037038196303581b1818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨562500000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634e3631a2c636319631b1c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULULULUUUU row1_ULUUUULLUULULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610f6171b8c84c6171b8c8631bcb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULULULUUU row1_ULUUUULLUULULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d6284d6286b18426c62711638d31a886353188b8d8c698c634434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULULULUU row1_ULUUUULLUULULULUL

end HeunSpectralTrees.Finite.High.Generated

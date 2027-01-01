module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2c627110c62711638d31e884e27308738b189c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULULUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610e61713884c6271318422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULLULULUUU row1_ULUUUULULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610c622c6173886b18814e71713887131a81631388b1e98c4439c5c4e20a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULLULULUU row1_ULUUUULULLULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac62614c626162b1a83188a0c63127116313158d41398c4886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULLULULU row1_ULUUUULULLULULL

end HeunSpectralTrees.Finite.High.Generated

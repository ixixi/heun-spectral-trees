module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c56c563034c636315a2c60634263435a13703181b1818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUULUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c62b630b181a631b18ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUUUULUUU row1_ULUUUULLULUUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUULUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634f71a2c63631a631b18d10c63631a631b18d16353818c09b18d8e06884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUUUULUU row1_ULUUUULLULUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUULLU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e3631a7b8d10d631a63d1631b18d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110c6263116b18d31e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUUUULLU row1_ULUUUULLULUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUUUUULU row1_ULUUUULLULUUUUULL

end HeunSpectralTrees.Finite.High.Generated

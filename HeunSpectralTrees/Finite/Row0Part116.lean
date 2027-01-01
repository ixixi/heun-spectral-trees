module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c44e063022c606b0263031a116e363035a19631b181ad0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULULUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c713638194f6311971b118c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLUULULUU row0_ULUUUULUUULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7034c63631a2c6303703181a631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634e3631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLUULULLU row0_ULUUUULUUULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLUULULU row0_ULUUUULUUULLUULULL

end HeunSpectralTrees.Finite.High.Generated

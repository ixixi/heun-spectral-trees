module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f131c9b9c9cf4d1428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLULUU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac0d606d606b434c686b436b435a1a2e7a46b035a1b5c18c2e0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLULUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc626c46b034c60630363035a1a2f623581971b581ac0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULULLULUU row0_ULUUUULUUUULULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6e26234e0630363031a1a2e71318997b581ac0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7032c7370318194c639973898c4ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULULLULLU row0_ULUUUULUUUULULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULULLULU row0_ULUUUULUUUULULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULULLUU row0_ULUUUULUUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULLL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 11) (bits := 0x1f9cdce68a14288)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUUULULLU row0_ULUUUULUUUULULLL

end HeunSpectralTrees.Finite.High.Generated

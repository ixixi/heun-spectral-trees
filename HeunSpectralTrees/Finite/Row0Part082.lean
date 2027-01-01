module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULULUUU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e26c571062b8432c62723630b18431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULULUUL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c5706c5710630b8834d686b436b14358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUULULUUU row0_ULUUUULUUUULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULULUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626d606b434e0630363431a1a2c6363035a19639b5a1ad0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUULULUU row0_ULUUUULUUUULUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606c6863434c6370381a2d686b436b4358a1a6303181b1a18d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e07034c63631a2e0630363031a1a631b81c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUULULLU row0_ULUUUULUUUULUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUULULU row0_ULUUUULUUUULUULULL

end HeunSpectralTrees.Finite.High.Generated

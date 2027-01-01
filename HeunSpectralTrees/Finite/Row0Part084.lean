module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLLUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac0d686d6862b834c6863436b435a1a2c736b435a197389b5c18ae10ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLLUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c626e07032c606b03630318194c6363031819631b181ad0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUULLLUU row0_ULUUUULUUUULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLLLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e06c6063034c636381a2c60634363435a1a703181b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLLLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c703703181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUULLLLU row0_ULUUUULUUUULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUULLLU row0_ULUUUULUUUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1f3d38dc693d8c698c6e73499428)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

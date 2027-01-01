module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c631a63190e6386319631b58c3818c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af4c63630a0c6863422c61630a630bd8506bd3d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a0f63022d6a6b15063131a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULUULLLU row0_ULUUUULUUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULUULLU row0_ULUUUULUUULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4e716c562a631388b0c626b5063135a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d4c6a6d6a6b530c626310631318832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULULUUUUU row0_ULUUUULUUULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263130d7106b832c62631363535a987131883898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULULUUUU row0_ULUUUULUUULULUUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2e716c627163138b0c62631363531a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d4c6a6d6a6b530e263107318832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULUUUUUUU row0_ULUUUULUUULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e26c6263130d7063432c61630b730b98587318835c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULUUUUUU row0_ULUUUULUUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af4f63a0c6063032c63631a631b58d06b835c190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684e2632d787b18c2631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULUUUULU row0_ULUUUULUUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULUUUUU row0_ULUUUULUUULUUUUL

end HeunSpectralTrees.Finite.High.Generated

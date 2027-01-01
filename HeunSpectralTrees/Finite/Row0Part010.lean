module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad0c606c6163886b434d708630363cb98e435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c6c61630863434c68630b18427035a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULULUUU row0_UUULUULULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4c6a6c630a638530c61630b631b18c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c6c794c617bca0c7631971318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULULULUUU row0_UUULUULULULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ec630c6363182d6308631b18c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULULULUU row0_UUULUULULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2e16c61630b0c61630b7531a982f7963b1c8630b85b1858c2c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x18d0d782c686bc16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULULULLU row0_UUULUULULULULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULULULU row0_UUULUULULULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULULUU row0_UUULUULULULUL

end HeunSpectralTrees.Finite.High.Generated

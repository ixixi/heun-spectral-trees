module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0e06c6163086b434c686303630b18435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c6d630863434e063630b18431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULULLUU row0_UUULUULULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULLLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c632e27110e717138886c637117131e8863b1cb89c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULLLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ad0d686d63086b432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULLLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULULLLUU row0_UUULUULULULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c606c6063032c7173c8630b18437bcbd8c643185cf2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULULLLU row0_UUULUULULULLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULULLU row0_UUULUULULULLL

end HeunSpectralTrees.Finite.High.Generated

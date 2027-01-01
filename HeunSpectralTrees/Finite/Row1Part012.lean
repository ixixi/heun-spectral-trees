module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLLU : Verified 1 ⟨⟨875000000,947916666⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec72e26390e2637131963139b898c84c6163630b58730b5b898dce422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLLLUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0d6384c6363b1c22c62638116d6863b1c2631b1d8e1163181318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLLLUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c684c7026e06b4263132c606b8426318136303858c21318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLLLU : Verified 1 ⟨⟨875000000,947916666⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULLLLLUU row1_UULUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLLLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c614c616d630a71388b0d63ca70b18e507388b89c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_UULUULLLLLU row1_UULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULLLLU row1_UULUULLLLL

end HeunSpectralTrees.Finite.High.Generated

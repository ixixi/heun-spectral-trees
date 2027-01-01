module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLUUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c6c62632c62636313990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLUULU : Verified 1 ⟨⟨911458333,947916666⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae10c6163084c6363186b1b858c22c60630263031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLUULL : Verified 1 ⟨⟨875000000,911458333⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c6163084c7638631b58c22e06302630318116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLUUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULLULLUULU row1_UULUULLULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULLULLUUU row1_UULUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLULU : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18e04e063022e0630263b1d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLULL : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c60634c606342638132c6063634381a63031b5c218c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULLULLULU row1_UULUULLULLULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLU : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULLULLUU row1_UULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLLU : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c622c6263110d630a630b6b185318582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c763194c63631b18ca0e163180a70b1853630b818c053858e02982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULLULLLU row1_UULUULLULLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULL : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_UULUULLULLU row1_UULUULLULLL

end HeunSpectralTrees.Finite.High.Generated

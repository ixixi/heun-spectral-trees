module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLUUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50e06e61713086b1434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLUUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6c63a0f6b82c63630b15a62b1b81858c2d07139b18c09c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLLUUU row1_ULUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLULUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec72c6363194c63631963031b1818ca0c70263116318d31c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLULULU : Verified 1 ⟨⟨911458333,947916666⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c616c617388630380b4c63631b18c270358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLULULL : Verified 1 ⟨⟨875000000,911458333⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0d63084c76bc22d6b426318116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLULUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLLULULU row1_ULUULLLULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLULU : Verified 1 ⟨⟨875000000,947916666⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLLULUU row1_ULUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLULL : Verified 1 ⟨⟨875000000,947916666⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c614e616d6b630b185a0c630a6b1e50635318a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLLULU row1_ULUULLLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLU : Verified 1 ⟨⟨875000000,947916666⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULLLUU row1_ULUULLLUL

end HeunSpectralTrees.Finite.High.Generated

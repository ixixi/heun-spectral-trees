module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c61630a6c6a630b18530c6a630b185363531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c6b4c6b635a0c62635363131a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULULULUU row0_ULULULULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d630a6c6a6b18530c626b1853635358c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6c634c63635a0e2631371318982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULULULLU row0_ULULULULULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULULULU row0_ULULULULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULLU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c604c71a2d71a70b8d06b8389c4194c61630b63831a0b9c41ae05a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e22c6a631850631b1ac14c562b630380b181c05a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULULLU row0_ULULULULULLL

end HeunSpectralTrees.Finite.High.Generated

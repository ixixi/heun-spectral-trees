module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULULUU : Verified 0 ⟨⟨750000000,825000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ef2c6363194e06363196314318a1b81c0ca0c6a62b62b185318a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULULUL : Verified 0 ⟨⟨750000000,825000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c54d7b0a0c76b182)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULULU : Verified 0 ⟨⟨750000000,825000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULULUU row0_ULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULULLU : Verified 0 ⟨⟨750000000,825000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c614d630a6c71a6318532c6170380a630b18a18c05371b18ad3185c0f2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULULLL : Verified 0 ⟨⟨750000000,825000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d6c632d635a71b8990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULULL : Verified 0 ⟨⟨750000000,825000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULULLU row0_ULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUL : Verified 0 ⟨⟨750000000,825000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUULULU row0_ULLUULULL

end HeunSpectralTrees.Finite.High.Generated

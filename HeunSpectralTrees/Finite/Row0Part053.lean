module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULULU : Verified 0 ⟨⟨750000000,825000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2e1634c77031a2c7630b1a6bb5c218d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULULLU : Verified 0 ⟨⟨750000000,825000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c686f036b18432c634370b1c4374358c21b9e58ec632190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULULLL : Verified 0 ⟨⟨750000000,825000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f2c63196e36319630b18c68b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULULL : Verified 0 ⟨⟨750000000,825000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UULLUULULLU row0_UULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUL : Verified 0 ⟨⟨750000000,825000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UULLUULULU row0_UULLUULULL

end HeunSpectralTrees.Finite.High.Generated

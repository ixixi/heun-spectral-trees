module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0d684e27106c630a638507138832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLUUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c614c70a0e27106c630a6318507538832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLUULLLUUU row0_UUULUULULLUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c0c6e263032c60637131190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLUULLLUU row0_UUULUULULLUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c634c71a0c60630b18426e36385a7b18d06b1e5358c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLLULU : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨906250000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c61630b4e36b185a0e163b18ca70bd8e506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLLULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨875000000,906250000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c6d70b4d635a0c630a6318506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULLUULLLLULU row0_UUULUULULLUULLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLUULLLLUU row0_UUULUULULLUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4e26c6302631132e263111713188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLUULLLLU row0_UUULUULULLUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLUULLLU row0_UUULUULULLUULLLL

end HeunSpectralTrees.Finite.High.Generated

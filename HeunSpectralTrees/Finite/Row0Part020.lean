module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c61630863034c60630b18426318132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6e1630863034e0630b18426318132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLLUUU row0_UUULUULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c602d6b6b858630b185b1858c2c14c60630163cb1e4385ad8c2d60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c602e16b6b58630b185b1858c2c14e06301630b184385adc2d60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLLULU row0_UUULUULULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLLUU row0_UUULUULULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c6863034c636b43181a2c636b43181a631b5a18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLLLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6e07032c616308630b1843630b1e431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c632c61630870b843630b18431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLLLLU row0_UUULUULULLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLLLU row0_UUULUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULLLU row0_UUULUULULLLL

end HeunSpectralTrees.Finite.High.Generated

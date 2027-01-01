module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUULUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ed74c76ba0c6a6b6353182c606216c60636b031a6313188318197130b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUULUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c74c62632c63a6313190c6163086)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULUULUU row0_UUULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUULLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610d636b184c60636bb5c22c6263116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610d636b184c6163086b1b58c22c630263116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUULLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULUULLUU row0_UUULUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUULLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c604c631a2e0616c631a6318d17130b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUULL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULUULLU row0_UUULUULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULUUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULUULU row0_UUULUULUULL

end HeunSpectralTrees.Finite.High.Generated

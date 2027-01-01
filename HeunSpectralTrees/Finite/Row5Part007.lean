module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLUUUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614e0630263116e062263116303113188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLUUUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c6222c4622630358116c46226311b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLUUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row5_UULUULLUUUUU row5_UULUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLUUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c663116c671b110d62a630b18536313188b1898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row5_UULUULLUUUU row5_UULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1e22e10e1631311888b6b18c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row5_UULUULLUUU row5_UULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLULUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c61630b4e3796b0318ca0c6a631536b5b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLULUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ee34e263532c63638ca6385358c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLULU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row5_UULUULLULUU row5_UULUULLULUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLULL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e10c626310630b18c05398c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row5_UULUULLULU row5_UULUULLULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row5_UULUULLUU row5_UULUULLUL

end HeunSpectralTrees.Finite.High.Generated

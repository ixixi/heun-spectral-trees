module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c72e26390c6163086c630271319631813898c8630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e7010c6163086c6263111630b6313188b18584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULLULUUU row0_UUULUULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c72c606390c6163086c63026313196303180b6318131898cb118c0584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e16c61630b0c6302631811623180b63181318c08b18584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULLULULU row0_UUULUULULLULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLULUU row0_UUULUULULLULUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c6063022c606302630318110c60634163035a0a63435a0b1a1ad0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c602c6063014c6063016303180a0c607196303180a630318cb1818c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLULUULUU row0_ULUUULLLULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c61630a630b18502c62631163131888630b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLULUULU row0_ULUUULLLULUULL

end HeunSpectralTrees.Finite.High.Generated

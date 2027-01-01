module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c6063022c606302630318110c6063016303180a6303180b1818d0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61703180a0c6170380a630b1818c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLULULLUU row0_ULUUULLLULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c61630a630b18502c61630a630b1850630b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLULULLU row0_ULUUULLLULULLL

end HeunSpectralTrees.Finite.High.Generated

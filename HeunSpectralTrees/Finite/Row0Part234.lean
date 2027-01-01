module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c630a6c61630a62b18530c630a631362b185318a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ec634c63631a0e263107138832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLULUUUU row0_ULUUULULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e6e27130e63713982c62a631363185318a986313189b1c098c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULLULUUU row0_ULUUULULLULUUL

end HeunSpectralTrees.Finite.High.Generated

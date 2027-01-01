module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634c6362b1a0c7631a631b18d02c5630a630b1850631d318e816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec634c63631a0c63a63b18d02c6a631850631318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULUUUULUU row0_ULUUULULUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,437500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c6a0e263102e271073816c638631b18c263d318e81630318a13898c40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUUUULU row0_ULUUULULUUUULL

end HeunSpectralTrees.Finite.High.Generated

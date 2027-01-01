module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c61630a6c61630a630b818530c5630a630b18506b18531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d630a0c6a6b18506c62635063131a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULUUUUUU row0_ULULULULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUUULU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614d630a6c5630a62b18530c6a6b1850635318a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c620e263506e2710738832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULUUUULU row0_ULULULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULUUUUU row0_ULULULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6f2c631a63190c6863437038196381318c09b5c18c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULUUUU row0_ULULULULUUUL

end HeunSpectralTrees.Finite.High.Generated

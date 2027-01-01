module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce6e27130c6863032c6a63536315318a9863131883898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUUUUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c630e07032e271363131898738831c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUUUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLLUUUUU row0_ULULULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUUULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e0c682d71063816c626310713188163131a831898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUUULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c607016e71713888713188389c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUUUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLLUUULU row0_ULULULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULLLUUUU row0_ULULULLLUUUL

end HeunSpectralTrees.Finite.High.Generated

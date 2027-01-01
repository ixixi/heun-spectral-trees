module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULLUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c630c616b630b18584c563087bcb1de426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULLUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6063016e26319631318c87131cb1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULLUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULLULLUUU row0_ULULULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULLUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610d6286c617bc8630b1dc434d718631b5ac26b431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULLU : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLULLUU row0_ULULULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2e062b63194c636396343185b1818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULLULLU row0_ULULULLULLL

end HeunSpectralTrees.Finite.High.Generated

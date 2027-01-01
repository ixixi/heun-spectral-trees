module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1af610c6363971318cbc09c584c7631431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e06c632d630b635389e58638c358c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULLULUUU row0_ULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULULUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2ea7190d6b426318d1703cb1c618f0531c098c614c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULULUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610c7026381970388b1c09c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULLULULUU row0_ULULLULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1c0e36318582c71163110785389c45b1ac098c44e0638422c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULLULULU row0_ULULLULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULLULUU row0_ULULLULUL

end HeunSpectralTrees.Finite.High.Generated

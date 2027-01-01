module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLLUUU : Verified 0 ⟨⟨675000000,750000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0c686d73c86b18434c787b1ac270318a132e062bd842638116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLLUUL : Verified 0 ⟨⟨600000000,675000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e20d7106e71063832c702616)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLLUU : Verified 0 ⟨⟨600000000,750000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLLUUU row0_ULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLLULUU : Verified 0 ⟨⟨675000000,750000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2f790e371962b189b58c2c84c68701630b1e98e43dac60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLLULULU : Verified 0 ⟨⟨675000000,750000000⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c7022c634274385d6110c617138cb70b185318d098e04582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLLULULL : Verified 0 ⟨⟨675000000,750000000⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac7010e36b18582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLLULUL : Verified 0 ⟨⟨675000000,750000000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLLULULU row0_ULLLULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLLULU : Verified 0 ⟨⟨675000000,750000000⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLLULUU row0_ULLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLLULL : Verified 0 ⟨⟨600000000,675000000⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c7084e07b1ac22e86b184263813188b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLLUL : Verified 0 ⟨⟨600000000,750000000⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLLULU row0_ULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLLU : Verified 0 ⟨⟨600000000,750000000⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLLUU row0_ULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLLL : Verified 0 ⟨⟨600000000,750000000⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e06b2f19781318590f0a630b71b1858c2d062b1432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLL : Verified 0 ⟨⟨600000000,750000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLLU row0_ULLLL

end HeunSpectralTrees.Finite.High.Generated

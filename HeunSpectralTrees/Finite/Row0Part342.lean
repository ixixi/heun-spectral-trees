module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c4e463222c4630271b8d163138dc68863185b18988c604cbcdcc626422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLULUU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d684c630363181a2c60630263181b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLULUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c604e3631a2c60630271b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLULU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULLLULUU row0_ULULULULLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d0c6263102e160631131c414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULULLLULU row0_ULULULULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULLLUU row0_ULULULULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLLU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c44c7214e1630a70b8506313181c68bc658e32822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0e702e6071318814c70a6b1850631318c08b1898e34422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLLL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULLLLU row0_ULULULULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULLLU row0_ULULULULLLL

end HeunSpectralTrees.Finite.High.Generated

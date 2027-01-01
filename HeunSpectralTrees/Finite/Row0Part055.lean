module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UULLULU : Verified 0 ⟨⟨750000000,900000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c54c7030a0c563082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLULLU : Verified 0 ⟨⟨750000000,900000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f0c68630b63180b818c0584d703180a70b1a1c0c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLULLL : Verified 0 ⟨⟨750000000,900000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c719630b4e3630318cb818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLULL : Verified 0 ⟨⟨750000000,900000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_UULLULLU row0_UULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUL : Verified 0 ⟨⟨750000000,900000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_UULLULU row0_UULLULL

set_option maxHeartbeats 20000000 in
theorem row0_UULLLUUU : Verified 0 ⟨⟨675000000,750000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e04c702c607012)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLLUUL : Verified 0 ⟨⟨675000000,750000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac610c7016e170b6b8cb1a584c6b635a6b85b858e02d0713188b1c298e04432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLLUU : Verified 0 ⟨⟨675000000,750000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_UULLLUUU row0_UULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UULLLUL : Verified 0 ⟨⟨600000000,675000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad6c62634b0e07016eb6b1898630b9c43630b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLLU : Verified 0 ⟨⟨600000000,750000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_UULLLUU row0_UULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UULLLL : Verified 0 ⟨⟨600000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ec634c71a6318532e2696e370b185a6318c0d318c299635380b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLL : Verified 0 ⟨⟨600000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_UULLLU row0_UULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0e250e2710616381389b8084)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e10e17084c6b6358635b1ac22e60631302630318135a1ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c6063022e63031110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLLUULLUU row0_ULUUULLLLUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e10e17084c616358635b1ac22e607302635b1ac31ad8d6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c6063022e3017180a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLLUULLLU row0_ULUUULLLLUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLLUULLU row0_ULUUULLLLUULLL

end HeunSpectralTrees.Finite.High.Generated

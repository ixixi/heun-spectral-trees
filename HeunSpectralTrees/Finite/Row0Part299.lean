module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULLUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac56e06170380b4e061634380b631431a0b158c218e305a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c47014c606b827031a116c6301635a0b635c0b118c2c6a05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULULUULLUU row0_ULUULULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac60794e36385a0c631a71b158ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUULULUULLU row0_ULUULULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 13) (bits := 0x1fe9c4c712698e34e71363d3d8c69a4c9428)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

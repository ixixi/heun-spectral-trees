module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULLU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6363194f7970381b818ca0c61631b1ca630b18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULLLU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50e0616d686b432c6163086343180b631b18c358c2190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULLLL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c632c61630b71b590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULLL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULUULLLU row0_ULULULUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULUULLU row0_ULULULUULLL

end HeunSpectralTrees.Finite.High.Generated

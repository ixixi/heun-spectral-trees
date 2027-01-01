module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e271363190e271363196313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634c7132c63631a631318990c606343631318996b435c41b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUULULUUU row0_ULUUULLUUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c6263110c6263117b18d31e884c617b88631bcb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUULULUU row0_ULUUULLUUULULUL

end HeunSpectralTrees.Finite.High.Generated

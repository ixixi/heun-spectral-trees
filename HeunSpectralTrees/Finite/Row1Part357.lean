module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUULUU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e070a6c6a62b18532c702630b1813630318131a18d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a6c686b422c62630b18536318531858c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUULU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUULUULUU row1_ULUUUULLULUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c626e0631a2c626313631318990c626313631318996313189b189ae04c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUULUULU row1_ULUUUULLULUUULUULL

end HeunSpectralTrees.Finite.High.Generated

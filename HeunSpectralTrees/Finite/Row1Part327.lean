module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULUUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e6313288e170a71b8d06385b1c2d35c2dac616837189c6c634d082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e713288d71870b8c2635b1c6431ad8e16137189c6e34d082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUULULUUUU row1_ULUUUULLUUUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e68c6270381373c582c7346303831898c41c622194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUULULUUU row1_ULUUUULLUUUULULUUL

end HeunSpectralTrees.Finite.High.Generated

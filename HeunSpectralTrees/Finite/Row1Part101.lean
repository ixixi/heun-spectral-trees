module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUUUUU : Verified 1 ⟨⟨1157552083,1166666667⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x188c42c46216c462162350b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUUUUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e0e2702c62706313816c6271063138816b18d318831898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULUUUUUU row1_ULUUUULUUUULULULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2c610e26073016e2716308631383189c0b4d60630b6b03185a1a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULUUUUU row1_ULUUUULUUUULULULUUUUL

end HeunSpectralTrees.Finite.High.Generated

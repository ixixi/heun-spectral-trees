module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c602e6063016e606b0171343980b4c61630b630b11885a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc0e602e6073016e6071301631303189a0b4c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULULUULUU row1_ULUUUULUUUULULULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c2c606216c616286b03180b4d60630b6b03185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUULLL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c42c46216c6168723980b4e1630b70b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULULUULLU row1_ULUUUULUUUULULULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULUULU row1_ULUUUULUUUULULULUULL

end HeunSpectralTrees.Finite.High.Generated

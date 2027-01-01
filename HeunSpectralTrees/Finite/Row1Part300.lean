module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUULLU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c732e2631371318990c713738996313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUULLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363190c6363196389b1c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULUUUUULLU row1_ULUUUULLUUUUULUUUUULLL

end HeunSpectralTrees.Finite.High.Generated

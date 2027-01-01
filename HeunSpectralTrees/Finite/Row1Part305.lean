module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULULU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e2f790c797b8c84e36319631b18c871b18cb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c710c6163c84f7171b18c87b8cb8d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUUULULU row1_ULUUUULLUUUUULUUULULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c71a6311631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c60630262318116311318a886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLUULLUUU row1_ULUUUULUUULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e27110c626311631318886d630a713886313188b189c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUULLUU row1_ULUUUULUUULLUULLUL

end HeunSpectralTrees.Finite.High.Generated

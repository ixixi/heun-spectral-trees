module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLULLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622f71a7bd10e3631a7b8d1631b18d38d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLULLUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c7a63117b8d3de886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLULLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLLULLUU row0_ULUUUULUUULLLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLULLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c5630a0c5630a631318886c626311631318886313188b1e98f4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLLULLU row0_ULUUUULUUULLLULLL

end HeunSpectralTrees.Finite.High.Generated

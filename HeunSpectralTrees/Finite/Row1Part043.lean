module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨164062500,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c630c637182e736398631b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,164062500⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce26c730c7363182c626313731898713189b9c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULUUULLLULUU row1_ULUUUULUUUULUUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6e32c6363190c6363197389b1cc84f71631b8c8631bcb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULUUULLLULU row1_ULUUUULUUUULUUULLLULL

end HeunSpectralTrees.Finite.High.Generated

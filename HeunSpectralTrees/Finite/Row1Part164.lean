module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2c637190e3719631b18c84c63719639b18c8631b18cb898c4d8e26426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173084c617388730b18dc6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULLULUU row1_ULUUUULUUUULLLULLULUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c7363110c73631173189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUUULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e2c6363110c636311631b1cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULLUUUULUU row1_ULUUUULLUUUUULLUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173884c617308730b189c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULLUUUULU row1_ULUUUULLUUUUULLUUUULL

end HeunSpectralTrees.Finite.High.Generated

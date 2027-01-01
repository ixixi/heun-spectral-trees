module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622c6263137b8d10e26313638d16313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e71363110c7363116313189b9c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLLULUULUU row1_ULUUUULUUUULLLLULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e6163138884e61631388863138b1898c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLLULUULU row1_ULUUUULUUUULLLLULUULL

end HeunSpectralTrees.Finite.High.Generated

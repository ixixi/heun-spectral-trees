module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce26c732c627116313188b0c627116313188b6313188b81c098c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c617138b0c61730b7138b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLULLUUUUU row1_ULUUUULUUUULLLULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e3790f71631b8c84e379631b18c8631b18cb1c4d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULLUUUU row1_ULUUUULUUUULLLULLUUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c6363190c6363197389b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e71363990c71363196313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULLLULUUUUUU row1_ULUUUULUUUULLLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6e32c6363190c6363196389b1cc84e71631b8c871bcb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLULUUUUU row1_ULUUUULUUUULLLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUULU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2c63790e379631b18c84c617308730b8de422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e610c6171bc84c56308630b98422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLULUUULU row1_ULUUUULUUUULLLULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULUUUU row1_ULUUUULUUUULLLULUUUL

end HeunSpectralTrees.Finite.High.Generated

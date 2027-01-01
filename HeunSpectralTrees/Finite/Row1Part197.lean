module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e6863016e616308631388b89c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2c610c6271173886c627116b886313188b898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLULUUULUUUU row1_ULUUUULUUULLULUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULUULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32c6363190c6363196389b1cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c7363990c736319730b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLULUUULUULU row1_ULUUUULUUULLULUUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULUUULUUU row1_ULUUUULUUULLULUUULUUL

end HeunSpectralTrees.Finite.High.Generated

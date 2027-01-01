module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee2c6363190c6379739b18c84c617308730b18de422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee2c63790c6379631b18c84c617308730b18de422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLUUULUUUU row1_ULUUUULUUUULLUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173084c56308630bd8426d686b18426b4358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLUUULUUU row1_ULUUUULUUUULLUUULUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e716e71631388b0c61631388b738b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLUUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e716e716313188b0c616313188b738b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUULLUUUUU row1_ULUUULLUUUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLUUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b0c61630b630b9c584d630b630b1858630b185b185ce2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLUUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULLUUUU row1_ULUUULLUUUULLUUUL

end HeunSpectralTrees.Finite.High.Generated

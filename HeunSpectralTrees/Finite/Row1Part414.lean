module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e716c616313188b0c6163886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLULUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e716c6173188b0e163188b70b18c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUULLULUUU row1_ULUUULLUUUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c632c61630b0c61630b630b1c584c61630b630b1858630b185b185ce2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULLULUU row1_ULUUULLUUUULLULUL

end HeunSpectralTrees.Finite.High.Generated

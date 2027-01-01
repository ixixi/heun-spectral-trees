module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c6063026c6063026b435a132c7026303181163435a13858c21c2c6108b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c6063026c70263031a132c6263031813630318135a1ac610990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUULLLUUUU row1_ULUUUULLUUUULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e22c6263116c63116313188b0c63116313188b63188b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUULLLUUU row1_ULUUUULLUUUULLLUUL

end HeunSpectralTrees.Finite.High.Generated

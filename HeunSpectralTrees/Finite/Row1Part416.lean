module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨812500000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e716c6171388b0c61738b630b89c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨750000000,812500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c632c61738b0c61630b630b9c582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUULLLLUUU row1_ULUUULLUUUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c6263110c62719631b18c84d62b6b18586b185b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULLLLUU row1_ULUUULLUUUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c710c6b63582c616358635b18c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610c6163084e36318631b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULLLLLU row1_ULUUULLUUUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLUUUULLLLU row1_ULUUULLUUUULLLLL

end HeunSpectralTrees.Finite.High.Generated

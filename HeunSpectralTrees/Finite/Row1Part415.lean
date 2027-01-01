module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLULLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6eb0c63034c6b6318586303858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610c617584c6b6358635b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULLULLU row1_ULUUULLUUUULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c626c62738b0d713631318982c61738b630b89c58630b185b189ce2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c6b0c606b432c6b631858634358c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLUUUULLLUUU row1_ULUUULLUUUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6d63130c6263502d630b630b18586b5b58c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6c630e7182c6363587031a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLUUUULLLULU row1_ULUUULLUUUULLLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULLLUU row1_ULUUULLUUUULLLUL

end HeunSpectralTrees.Finite.High.Generated

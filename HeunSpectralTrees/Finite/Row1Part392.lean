module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac56c61630b4c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c617030b4c61630b630b181c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULULUULULUUU row1_ULUUULULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac56c562b0c61630b630b18584c6363186b5b158ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULULUULULUU row1_ULUUULULUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6c562b4c5630b630b185a0c63631a6b5b158ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c636b15a0f631a631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULULUULULLU row1_ULUUULULUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULUULULU row1_ULUUULULUULULL

end HeunSpectralTrees.Finite.High.Generated

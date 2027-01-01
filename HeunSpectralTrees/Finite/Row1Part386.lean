module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULLUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac56c6162b0c61630b630b18584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULLUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c632c606303638194c606303631963035a1b1818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULUULUULLUUU row1_ULUUULUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac56c63790c636319631b18c84c6363186b1b15ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULUULUULLUU row1_ULUUULUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6c63794c636319631b18ca0c63631a6b1b158ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c630c6362b1584c787b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULUULUULLLU row1_ULUUULUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULUULUULLU row1_ULUUULUULUULLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLUUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c622c626350738814c626b507038116b89b898c4c31a9ae340a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d630a0d6a6b18502c62631163131888630b8d318d8d6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c6a0e263102e71738863535a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULUULLUULU row1_ULUUULLULUULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLULUULLUUU row1_ULUUULLULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0e22d71063414e7106311631b1ac3818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d682d6308630b18814c6263107131881630b184318d8d60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLULUULLULU row1_ULUUULLULUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULUULLUU row1_ULUUULLULUULLUL

end HeunSpectralTrees.Finite.High.Generated

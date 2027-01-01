module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c634f71a2c636381a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c703703181a631b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULULLULLUUUU row1_ULUUUULULULLULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee34f71a2c63631a71b18d10c617b0a7bcb18de502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLULLUUU row1_ULUUUULULULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e22c7a63110d6a62b18502c7a631171b18d3dc688631388bde98f4414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLULLUU row1_ULUUUULULULLULLUL

end HeunSpectralTrees.Finite.High.Generated

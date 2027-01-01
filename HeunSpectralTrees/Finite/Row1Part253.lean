module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e6312713189328c6263017303980a71318906313180b9c4dce0531898e2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c63639a28c62631363186b5389885b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULUULLUUU row1_ULUUUULULUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc6248c6170b185a63502e39147310b1858c2d35c4816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e63132f90c7363131899718c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULUULLULU row1_ULUUUULULUULUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULUULUULLUU row1_ULUUUULULUULUULLUL

end HeunSpectralTrees.Finite.High.Generated

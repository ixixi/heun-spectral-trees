module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULLUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4e0e170a63106e271173886313188b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULLULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634e3631a2c636315a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULLULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c70263116e1630a6b9318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULULLUULLULU row1_ULUUUULULULLUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLUULLUU row1_ULUUUULULULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULLLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d0c70b784f7971bca7bcbde502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c634e371a2e371971b18ca0f7971bca71bcb8dc6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLUULLLU row1_ULUUUULULULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLUULLU row1_ULUUUULULULLUULLL

end HeunSpectralTrees.Finite.High.Generated

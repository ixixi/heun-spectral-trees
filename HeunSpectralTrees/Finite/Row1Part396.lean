module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULLUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c614c5630a0c631a6319631b18d3189c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULLUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c622e063c26318110c687b18c27031e1171b18c318dad6135e1ec630884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULULULLUU row1_ULUUULULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULLLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c616c6362b5a0c5630a631380b6313188b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULLLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e0614e061634318ca0c687bc263035e117b8c318d8c61318dec630884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULULULLLU row1_ULUUULULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULULULLU row1_ULUUULULULLL

end HeunSpectralTrees.Finite.High.Generated

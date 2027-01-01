module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1fb8d318c4d128)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c48d6a6310630b1853189c2832e3346b8531858e029b189c42e214c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULLULU row1_ULUUULLULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

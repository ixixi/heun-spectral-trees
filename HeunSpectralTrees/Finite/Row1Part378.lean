module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨62500000,78125000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c7132c631194e47303189c1971a39818c4e0ca6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨62500000,78125000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e22c70b0c6063180b4c6363186b89b98c4c1631b1cc318c4dcc6260a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,78125000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLLUULU row1_ULUUUULLULLLUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c7016d70630b18432c6363181970b18431c5ce2190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c6270318132c636318197038131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULULUUUUUUU row1_ULUUUULLULULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c63132c719631318990c703631819638cb181ad0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULULUUUUUU row1_ULUUUULLULULUUUUUL

end HeunSpectralTrees.Finite.High.Generated

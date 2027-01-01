module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32c637190c636319631b18c84c6b7bc871bcb18dc6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULUUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f610c61631b8c84d6318631b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULULUUUU row1_ULUUULLULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d63084c63422c56308630b8d84263438d8c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULULUUU row1_ULUUULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c563084c606b8c22c616308630b1e4271b18c318d8d6114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c684c63022d6308630b184263c38d8c6114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULULULU row1_ULUUULLULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULULUU row1_ULUUULLULULUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLLUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨62500000,93750000⟩,⟨687500000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce602e4631138816c626311631318c86b8d38dc683dc69c6e340b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLLUUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨62500000,93750000⟩,⟨625000000,687500000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e602c626313816e7173888631318831898f40b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLLLUUU row0_ULUUUULLULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLLULU : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d2e710e2631071318816e7171388863131a831898f40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLLULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨62500000,78125000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c602e71071318816c707381631318831898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULLULLLLULU row0_ULUUUULLULLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULLLLUU row0_ULUUUULLULLLLUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac6e2617130c626162b63181388b898584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c7610c6361631b1c84c56308630b18d8426c63863b18427031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c573084c606b1426e0634263132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUUULLULLUU row0_ULUUUUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLULLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c626e2632c6870362b184318a1a638138990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULLULLU row0_ULUUUUULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUUULLULU row0_ULUUUUULLULL

end HeunSpectralTrees.Finite.High.Generated

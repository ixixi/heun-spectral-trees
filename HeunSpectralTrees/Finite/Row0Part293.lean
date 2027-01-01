module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULLUUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c606c7032c63036318194c630363181963035a1b181ad0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULLUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684d68630b18422c6270b18416a3add60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLLULLUUU row0_ULUUULLLLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c63110c606341735a084c61631b18ca63138cb1c0d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLLULLUU row0_ULUUULLLLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c63014e17180a0e071971b8ca63038cb8dc6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ae20c617084d6308630b1e422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLLULLLU row0_ULUUULLLLULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLLULLU row0_ULUUULLLLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 11) (bits := 0x1f38d38de2693988c44dcc4622691428)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

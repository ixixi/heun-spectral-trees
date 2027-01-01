module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLLUU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c2e0614c6863016b18431a0a0c562a630b818502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLLUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c607016343180a0d62a630b818502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULULULLLUU row3_UULUUULULULLLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c617030a0d62a7130b1a1c4506e26b15075358a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULULULLLU row3_UULUUULULULLLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6163084c6063422c5628630b184270318116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULUUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4d62a0c622e26b15063116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULULULUUU row3_UULUUULULULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e2c702616c686b1426311634358a13188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULULULUU row3_UULUUULULULUL

end HeunSpectralTrees.Finite.High.Generated

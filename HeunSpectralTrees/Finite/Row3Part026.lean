module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c6a0e22e6350616c562862b1426318116b43158a13188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1e0e06f2e063427116318130b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULULUUUU row3_UULUUULULUUUL

end HeunSpectralTrees.Finite.High.Generated

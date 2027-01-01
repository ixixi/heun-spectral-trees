module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e22c686b142638110e26b1506381162b18431858c2131818d0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e22e26350638114c686b1426381162b18431858c2131818d08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLULUUUU row3_UULUULLULUUUL

end HeunSpectralTrees.Finite.High.Generated

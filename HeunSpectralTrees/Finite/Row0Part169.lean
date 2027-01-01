module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ad6c636390e263639631389b18c84e0703631431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec630c6362b584f631a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLUUUU row0_ULUUUULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6d6384c7a2c636b186b5b158ac2631b818d14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLUUU row0_ULUUUULULLUUL

end HeunSpectralTrees.Finite.High.Generated

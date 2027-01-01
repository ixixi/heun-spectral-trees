module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c604e3631a2c63631a631b18d10c61630a630b1850631b18d318d8c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c622c6263110c626350631318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLULLUUU row0_ULUUULULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c631a2c63026318116c63027b18d16b181318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e22e27116e271171388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLULLULU row0_ULUUULULLULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULLULLUU row0_ULUUULULLULLUL

end HeunSpectralTrees.Finite.High.Generated

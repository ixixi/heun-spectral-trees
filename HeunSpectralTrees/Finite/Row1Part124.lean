module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce0e602c461630310b4c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c42c46216c463017303180b4e1630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULLULUUUU row1_ULUUUULUUUULULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c4616e26162310b4d6b6b85a0e606301630b185a630b185b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLULUUU row1_ULUUUULUUUULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac0c602c616230b4d6b6b85a0c60616b03180a630b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c42c61630b4c6b635a0c61630310a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLULULU row1_ULUUUULUUUULULLULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULLULUU row1_ULUUUULUUUULULLULUL

end HeunSpectralTrees.Finite.High.Generated

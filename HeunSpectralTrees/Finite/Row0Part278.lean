module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20f7182e371871b8c14c616308631b18c1630b9c4318d8d60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLUUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d682e163087b8c14c6163087b8c1630b184318d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUULLUUU row0_ULUUULLLUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLULU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c602d6863416d686b4171318835c60b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0e02c6063016c6063016b435a0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUULLULU row0_ULUUULLLUUULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUUULLUU row0_ULUUULLLUUULLUL

end HeunSpectralTrees.Finite.High.Generated

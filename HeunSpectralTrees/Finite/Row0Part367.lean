module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_LUUUU : Verified 0 ⟨⟨450000000,600000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x18e04e22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_LUUULU : Verified 0 ⟨⟨450000000,600000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c6c63632d630b630b719b1c1b8190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_LUUULL : Verified 0 ⟨⟨450000000,600000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec4c62631b132c626316f71a713638138dc09b990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_LUUUL : Verified 0 ⟨⟨450000000,600000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_LUUULU row0_LUUULL

set_option maxHeartbeats 20000000 in
theorem row0_LUUU : Verified 0 ⟨⟨450000000,600000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_LUUUU row0_LUUUL

set_option maxHeartbeats 20000000 in
theorem row0_LUUL : Verified 0 ⟨⟨450000000,600000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e32c63194c63136b635b5a2c631963c0ba18d0ca713185b15b18d8c658ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_LUU : Verified 0 ⟨⟨450000000,600000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_LUUU row0_LUUL

set_option maxHeartbeats 20000000 in
theorem row0_LULU : Verified 0 ⟨⟨300000000,450000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18c7016c6063016c634c6273818b63318b7b1ca0c606163026)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_LULL : Verified 0 ⟨⟨300000000,450000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c4e3630b7a2c71b116385b15b58d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_LUL : Verified 0 ⟨⟨300000000,450000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_LULU row0_LULL

set_option maxHeartbeats 20000000 in
theorem row0_LU : Verified 0 ⟨⟨300000000,600000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row0_LUU row0_LUL

set_option maxHeartbeats 20000000 in
theorem row0_LL : Verified 0 ⟨⟨0,300000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f190c7c8785b1859631c2d8bad8c2d898acc80)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_L : Verified 0 ⟨⟨0,600000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row0_LU row0_LL

end HeunSpectralTrees.Finite.High.Generated

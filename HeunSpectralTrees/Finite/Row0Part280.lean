module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac610c617bc84d6308630bd8426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f610c61713086e379631b18c86313cb1898c6434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLUULUUUU row0_ULUUULLLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c686d63086b18434e06342631a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUULUUU row0_ULUUULLLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c6163084d628630b18426c686b1842630358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c6063034c6263132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUULULU row0_ULUUULLLUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUULUU row0_ULUUULLLUULUL

end HeunSpectralTrees.Finite.High.Generated

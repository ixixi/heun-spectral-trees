module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUUUUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c627038132c6263031813630318131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUUUUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c6270381370318131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUUUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULLLUUUUUU row3_UULUUULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUUUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc626e3631a2c6263136313818990c63136313189963189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLLUUUUU row3_UULUUULLLUUUUL

end HeunSpectralTrees.Finite.High.Generated

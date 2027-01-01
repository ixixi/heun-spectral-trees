module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUULU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c632e063190d687131a1963131ac31a1ae20c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUULL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c622c6263990c6271b8d170381318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULLLUUULU row3_UULUUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUULUU : Verified 3 ⟨⟨954545454,988636363⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e22d631a63d10c6a63516313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUULUL : Verified 3 ⟨⟨954545454,988636363⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c6263110c626311639bdc6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUULU : Verified 3 ⟨⟨954545454,988636363⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLLUULUU row3_UULUUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUULL : Verified 3 ⟨⟨954545454,988636363⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1e2c63110c7117318886e1638c863188b1898e6434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLUUL : Verified 3 ⟨⟨954545454,988636363⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLLUULU row3_UULUUULLLUULL

end HeunSpectralTrees.Finite.High.Generated

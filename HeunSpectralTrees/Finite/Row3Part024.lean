module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c684c7026e2732d71062b98427131a116388315cc2131c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULULUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e2710e61713886e271631318887130b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULULULU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c6263132c60630263431a137031813818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULULULL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e2c70263110c6271703181318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULULUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULUULULULU row3_UULUUULUULULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULULU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULUULULUU row3_UULUUULUULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULULL : Verified 3 ⟨⟨954545454,988636363⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae610d73086c6171388630b89c434c6287436b184358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUULULU row3_UULUUULUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULUULUU row3_UULUUULUULUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec70c6163630b184c63631863180b85b18c05ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606e1708630b4c626303196c606b42623185363131818cb0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6063014e263116c616303180a713188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLUULULULUU row0_UUULULLUULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c63020c6163086c631a6318d0631318832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLUULULULU row0_UUULULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLUULULUU row0_UUULULLUULULUL

end HeunSpectralTrees.Finite.High.Generated

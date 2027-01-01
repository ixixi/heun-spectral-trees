module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec70c6163630b184c76386380b5b18c05c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULLLUU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ef794c77b1ca0e7063b1c16c617037b1cbd8e4263131d8e0b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULLLUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e063014c6063116c616303180a6303188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULLLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLUULULLLUU row0_UUULULLUULULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULLLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e16e270b0c631a6318d071318832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLUULULLLU row0_UUULULLUULULLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLUULULLU row0_UUULULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULLU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6063194c61631b18ca0e16363180b185a70b1b18c058c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULLLU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2e16c607b1c16303180b4c61630b630318d8c60b181ef05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULLLL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c636303194c63631b181c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULLL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLUULLLU row0_UUULULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLUULLU row0_UUULULLUULLL

end HeunSpectralTrees.Finite.High.Generated

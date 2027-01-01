module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULLUU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c606c6063434c63630381a2c6063436b435a1a70381b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULLUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c6363194c63631970381b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULUULULLUU row0_ULULUULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULLLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c6063034c636381a2e0630363031a1a6381b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULLLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6f2c6363194c636319631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULUULULLLU row0_ULULUULUULULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULUULULLU row0_ULULUULUULULLL

end HeunSpectralTrees.Finite.High.Generated

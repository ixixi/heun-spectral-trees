module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULUUUU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563086c616308630b18434d686b436b14358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULUUUL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d686d6286b1434c6063036b435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULUULULUUUU row0_ULULUULUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c632c6063437038194c6063036b435a1a70381b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULUULULUUU row0_ULULUULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULULUU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d686d686b18434c6063436b435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULULUL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c686c686b434c60630363031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULUULULULUU row0_ULULUULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e0630363194c6303631963031a1b818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULUULULULU row0_ULULUULUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULUULULUU row0_ULULUULUULULUL

end HeunSpectralTrees.Finite.High.Generated

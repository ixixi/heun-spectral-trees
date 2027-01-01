module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610d636b184d6863b1c22c630263116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d636b184d6863b1c22c630263116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLULUUU row0_UUULUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6e26b0c62636313182e2711630b71388b185871388b185b89c458c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f2c6363194c6163180a6c79631b18ca630b18c0530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6063194c6263116c6171b18ca630b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLULULULUU row0_UUULUULLULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c614c6a6c630a63530c630a631850638531c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLULULULU row0_UUULUULLULULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLULULUU row0_UUULUULLULULUL

end HeunSpectralTrees.Finite.High.Generated

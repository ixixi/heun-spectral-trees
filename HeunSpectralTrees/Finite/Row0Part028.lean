module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c6c61630c6163630b182e2711630b71388b185871388b185b89c458c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULLLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c632f787bc14c63026318116c63196b0318ca6311318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6063014c6263116c616303180a6313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLULULLLUU row0_UUULUULLULULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e14c626c70a63130c630a638536318531c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLULULLLU row0_UUULUULLULULLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLULULLU row0_UUULUULLULULLL

end HeunSpectralTrees.Finite.High.Generated

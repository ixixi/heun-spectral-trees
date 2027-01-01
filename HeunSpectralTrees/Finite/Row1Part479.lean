module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULULUU : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c61631b8ca0e3631a71b18d1631b1c0d318d8e06884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULULUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c7026318110c630263031a11630318131a1ad0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULULU : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLULULULUU row1_ULUULLULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad4d630a0d630a630b18502c62631163131888630b1e531e5c0e32814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULLULULULU row1_ULUULLULULULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec634f63a2c6363031a63b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c6e0632c68630363438194c607036303196b18435a1b58c218c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULLUULUUU row1_ULUULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULULUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c686c616b630b1584c56308730bdc426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULULUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c63790e71063816c62631963d318c863131a831d8c60b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLUULULUU row1_ULUULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610c607016f79631b1c8738831c0b4c607036b5b5ac26b431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLUULULU row1_ULUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLUULUU row1_ULUULLUULUL

end HeunSpectralTrees.Finite.High.Generated

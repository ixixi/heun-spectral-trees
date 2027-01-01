module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e610c616c62716318538887388380b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUUULUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c7026c616363030b15a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUUULUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c2c56c70630163030b4c707017030b71318835c0b9c418c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUUULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLUUULUU row1_ULUULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUUULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec630c563630b1584c6363b1c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLUUULU row1_ULUULLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLUUUU row1_ULUULLUUUL

end HeunSpectralTrees.Finite.High.Generated

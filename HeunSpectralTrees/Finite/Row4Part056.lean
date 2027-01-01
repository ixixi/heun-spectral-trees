module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4622e146a26385b8c3ad8116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUULUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1cc0e371863022e170a630b185070b18c5b1898c62c318c2d8c616116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLUULUU row4_UULUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1e02e062718982f117189190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULUULLUULU row4_UULUULLUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae20e22c606b4263110e26b150631162b153158a83818c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04e22e2635063114c606342638116b535a831818c08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULLULUUUU row4_UULUULLULUUUL

end HeunSpectralTrees.Finite.High.Generated

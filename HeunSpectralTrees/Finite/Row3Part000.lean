module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUUU : Verified 3 ⟨⟨818181818,1090909091⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4eac63813087034e22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c4ee2e070263634390c68637017318831b1c84c6262b10732)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULUUL : Verified 3 ⟨⟨818181818,954545454⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cac57030a0f102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULUU : Verified 3 ⟨⟨818181818,1090909091⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row3_UUULUUU row3_UUULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULULU : Verified 3 ⟨⟨818181818,1090909091⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 11) (bits := 0x1aebb853587a5ad8c29c16b5898c42730)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULULL : Verified 3 ⟨⟨818181818,1090909091⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4c2d6b1a6b71d8d28397134b1858c298d8c2c4e420)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULUL : Verified 3 ⟨⟨818181818,1090909091⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row3_UUULULU row3_UUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULU : Verified 3 ⟨⟨818181818,1090909091⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UUULUU row3_UUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c2c4c616a0c6306c6162630b1b5063432c67633863143194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUUUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac620c6c66b10632c626b8630394)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row3_UUULLUUUUU row3_UUULLUUUUL

end HeunSpectralTrees.Finite.High.Generated

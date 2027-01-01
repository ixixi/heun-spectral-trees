module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d0c6163086c626310738b1a432d630b6a358190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d0c6063026c606302630b58132c6630b631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULLULULUUUU row3_UULUUULLULULUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4d606d68631132c637318990c63036b03189a1971b18cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLULULUUU row3_UULUUULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188e1686c4630b434d68630b436b03185a1a2e371a6389b1ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c6232e3631194f978a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLULULULU row3_UULUUULLULULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLULULUU row3_UULUUULLULULUL

end HeunSpectralTrees.Finite.High.Generated

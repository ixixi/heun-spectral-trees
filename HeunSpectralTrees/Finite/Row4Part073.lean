module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e56c7027116381388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e22c7027116e063027031a11630358c213818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULULUUUU row4_UULLUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c54f61630b185a0c76bd8502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row4_UULLUULULUUU row4_UULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e14e27116c6a63532c686b8426381318c08b630b1853185c0c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c70a6318530c636353a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row4_UULLUULULULU row4_UULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULLUULULUU row4_UULLUULULUL

end HeunSpectralTrees.Finite.High.Generated

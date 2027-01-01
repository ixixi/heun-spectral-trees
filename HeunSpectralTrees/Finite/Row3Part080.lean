module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4e56c7027116381388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e22c7427116c6062b184270358a1163431858c213a1ac508b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUULULUUUU row3_UULLUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c54f61630b185a0c76bd8502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULLUULULUUU row3_UULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c614e27116c6a63532d686b184270380b1a18d053630b81853185c0c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c70a6b18530c637b5ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row3_UULLUULULULU row3_UULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULLUULULUU row3_UULLUULULUL

end HeunSpectralTrees.Finite.High.Generated

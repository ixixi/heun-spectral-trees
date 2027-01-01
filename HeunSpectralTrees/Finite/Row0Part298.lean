module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6c72c6863437038194c62863143703819630b9843185c4c21b58a1ac50ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e6e30c571062b1a832e263136398730b89c5b9c45c4c622c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ee2c70b0c636319630b1c4584e063436b15b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUULULUULUULU row0_ULUULULUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULULUULUUU row0_ULUULULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2d7863194c719631b818c0ca0d7b0a630b18de502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUULULUULUU row0_ULUULULUULUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4ad631aa0c637b58c2631d163b5ac315adce6c72131dc0c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f4f2c7a73190c6263137399631b1188d31898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c8c7a7102c7a631b18d171c9084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULULUUUULUUU row0_ULUULULUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4f2c6263d10c63631a638d171b18d318d8c6884c57b08631bcb89cd8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUULULUUUULUU row0_ULUULULUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c563504e3422e1701713188b958f40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUULULUUUULU row0_ULUULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULULUUUUU row0_ULUULULUUUUL

end HeunSpectralTrees.Finite.High.Generated

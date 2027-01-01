module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c6263116c716313188b0c716313188b70b198c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c626c62630318132f3631318188990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e34c626b0318132c631363131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLULUULUU row1_ULUUULLLULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c732f190c7197884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLULUULU row1_ULUUULLLULUULL

end HeunSpectralTrees.Finite.High.Generated

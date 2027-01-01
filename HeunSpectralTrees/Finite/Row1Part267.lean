module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce20e02c62716318138884c606b1422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2e2610c62796318138884c6862b1422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULULULUU row1_ULUUUULULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c50c5713084c7022c62862b89842638116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULULU row1_ULUUUULULULULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c5630f6382c6162b7030b1858631b1858c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c62a6d6863432c606b4262b18537131a831c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac6c632e2630b6303190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULULULULU row1_ULUUULULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULULULUU row1_ULUUULULULUL

end HeunSpectralTrees.Finite.High.Generated

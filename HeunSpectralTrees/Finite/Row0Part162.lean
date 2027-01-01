module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c2c7027110c702631163035a131c0884c5628730b1898422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c631a63110c702631163035a13d8c6884c57308631b0b1898e422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULULULUU row0_ULUUUULULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ae610c563086e261730b631388b189c584c687036b184358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULULULU row0_ULUUUULULULULL

end HeunSpectralTrees.Finite.High.Generated

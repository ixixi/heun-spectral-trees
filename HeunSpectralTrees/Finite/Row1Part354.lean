module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULLUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f71a638d10f71a7b8d1631b18d38d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULLUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e22c6263110c626311631318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUUULLUU row1_ULUUUULLULUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e7163138886e717138886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUUUULLU row1_ULUUUULLULUUUULLL

end HeunSpectralTrees.Finite.High.Generated

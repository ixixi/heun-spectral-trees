module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c6263132e0630263031a13638131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨500000000,562500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e26c632c6263137138990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULLLLUU row0_ULUUUULULULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604c686b426c70270318132c622623581363031a131a1ac50990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨500000000,562500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c6263132c626311363813818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULLLLLU row0_ULUUUULULULLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULULLLLU row0_ULUUUULULULLLLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e2610c573086c6371631b18c863b0b189e434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c604c622c630263116c686b4263b181163431a131c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c627116c6302631163813188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULUULLU row0_ULUUUULULULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULULUULU row0_ULUUUULULULUULL

end HeunSpectralTrees.Finite.High.Generated

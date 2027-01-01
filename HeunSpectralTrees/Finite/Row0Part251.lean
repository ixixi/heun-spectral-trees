module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18c4c737075b822e724630b1c5b8dc683185cc622dcc626116f9ce4ca140)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c62702c639b814e71b8539e816313858c29ee340a6fcde68a140)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUULULU row0_ULUUULLUUUULULL

end HeunSpectralTrees.Finite.High.Generated

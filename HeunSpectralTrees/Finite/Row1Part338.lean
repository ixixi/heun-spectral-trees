module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cf48c62371863181b8c22e7a446231813581ae09bef48414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1e32e30f197184c624713189bde814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUUULULU row1_ULUUUULLUULUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

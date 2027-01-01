module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620c6263106d706b8832c6a7308738b9c4371318831898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce20e263106c6863432c62631063131a836b8839c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUUUUUUUU row1_ULUUULLUUUUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

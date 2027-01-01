module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620c626b506c626310631318832c6a6b506b535a83631318831898d4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620c6263106d706b8832c62631063131a837131883898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUUUUUUU row0_ULUUULLUUUUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

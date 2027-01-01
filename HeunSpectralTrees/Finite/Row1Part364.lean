module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLLU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163086c616308630b9c434d6308630b1843630b1843185ce21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLLL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63086d68630b18434c686b1436b18431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUULLLU row1_ULUUUULLULUULLLL

end HeunSpectralTrees.Finite.High.Generated

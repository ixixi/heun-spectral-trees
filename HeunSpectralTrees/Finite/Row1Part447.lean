module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c63132c7990c63631a63131a1ad09963189b189ac0c604c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c7022c626318990d686311a70b843185c611631b18d318d0d8d686886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLULULLU row1_ULUUULLLULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c488c626318997318c4c8630318c4cb1c606427cde68a02)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

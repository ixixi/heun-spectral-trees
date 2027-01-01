module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLLU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6173886c617388738b9c434c616310630b1843630b1843985ce21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163086d686b1432c616308630b9843630b18431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLLLLU row0_ULUUUULUULLLLLLL

end HeunSpectralTrees.Finite.High.Generated

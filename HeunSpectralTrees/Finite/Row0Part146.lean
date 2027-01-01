module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f71a63d10e371a7b8d1631b18d38d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c622c6263110c626311631318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULLLLUUUUU row0_ULUUUULUULLLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c627110c626311631318884c626311631318886313188b1e98c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLLUUUU row0_ULUUUULUULLLLUUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLULLUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac604c71a2c60634271b18d10c60634271b18d163435a13181ad0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLULLUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c70263110c62a6311703181318c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLULLU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULLULLUU row0_ULUUUULUULULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLULLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c627110c62711631318886c626311631318886313188b18c098f4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULLULLU row0_ULUUUULUULULLULLL

end HeunSpectralTrees.Finite.High.Generated

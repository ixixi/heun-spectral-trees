module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710e27163138886e2711631318886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLULUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2e27110c62711631318886e2711631318886313188b1c098c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULLLLULUU row0_ULUUUULUULLLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLULLU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e610e6173886e7173887138b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLULLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e71713886e717388631388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULLLLULLU row0_ULUUUULUULLLLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLLULU row0_ULUUUULUULLLLULL

end HeunSpectralTrees.Finite.High.Generated

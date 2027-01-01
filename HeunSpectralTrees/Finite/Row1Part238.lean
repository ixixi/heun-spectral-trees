module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLLUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e22c6263110c62711631318886c62631163d318886313188bdc698f4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLLUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710c61713886e71631318c87138b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULLLLUU row1_ULUUUULUULULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0d6286c5630862b18434c617308630b9843730b89c43985c4e21a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,140625000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLLLU row1_ULUUUULUULULLLLL

end HeunSpectralTrees.Finite.High.Generated

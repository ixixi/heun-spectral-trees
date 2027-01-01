module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUUUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622d631a63d10e3631a63d1631b18d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUUUUL : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c62631171b8d35c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUULUUUUU row1_ULUUUULLULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUUUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e27110e27163138886e2711631318886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUULUUUU row1_ULUUUULLULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUULU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e61713886e2716313888631388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUULL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac610c563086c617308630b9c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUULUULU row1_ULUUUULLULUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨109375000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUULUUU row1_ULUUUULLULUULUUL

end HeunSpectralTrees.Finite.High.Generated

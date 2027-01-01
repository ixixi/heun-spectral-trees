module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULULUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c622c61630a630b18110c60630270318116313189b1a1ad0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULULUUL : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c626311713189b1858c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULULUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUULULUUU row1_ULUUUULLULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULULUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc626e7132c62631371318990c626311631318886313188b1a98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUULULUU row1_ULUUUULLULUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULULLU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae26c732e263137318990e2711631318886313188b1a98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULULLL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6b63190c7363597389b9c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUULULLU row1_ULUUUULLULUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,109375000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUULULU row1_ULUUUULLULUULULL

end HeunSpectralTrees.Finite.High.Generated

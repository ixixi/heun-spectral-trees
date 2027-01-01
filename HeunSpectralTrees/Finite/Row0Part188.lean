module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634e63132c626313631318990c62631363131899631318c29b1898c54c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLLUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e7173886c616308738b89c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLLU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULUULLLUU row0_ULUUUULLULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLLLU : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef4e732f71a738990e263137318996313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLLLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c632c6363190c616308630b9c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULUULLLLU row0_ULUUUULLULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULUULLLU row0_ULUUUULLULUULLLL

end HeunSpectralTrees.Finite.High.Generated

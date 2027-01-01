module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110c62711631318886e7171388730b9c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUULUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e2710e71713886c62635063131a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULUULUU row0_ULUUUULUULULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e610c6173086e7106b8832e7171388730b89c43630b9843158c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULUULU row0_ULUUUULUULULUULL

end HeunSpectralTrees.Finite.High.Generated

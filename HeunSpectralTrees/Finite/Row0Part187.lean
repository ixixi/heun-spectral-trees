module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e27110e27163138886c62711631318886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLUUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c632e7373990e71713887138b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULUULLUUU row0_ULUUUULLULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLULU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e6173886c616388738b89c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac610c6163086c616308630b9c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULUULLULU row0_ULUUUULLULUULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULUULLUU row0_ULUUUULLULUULLUL

end HeunSpectralTrees.Finite.High.Generated

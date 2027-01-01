module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULLUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e2e0c626313816e2711631318886313188b1898e04432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULLUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e0e631163106e71738886313188b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULLU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUULLUU row0_ULUUUULLULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULLLU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e717138886e7173886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULLLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e716c71713188b0c716313188b638b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULLULUUULLLU row0_ULUUUULLULUUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULUUULLU row0_ULUUUULLULUUULLL

end HeunSpectralTrees.Finite.High.Generated

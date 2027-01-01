module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUULLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,117187500⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae10d7084c616308630b1c426c61708630b184263cb5c643dc65cc632130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUULLL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,117187500⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0d7084d6308630b18426e170870b842630b1c431c58e32130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLUULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,117187500⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULLUULLU row1_ULUUUULLUUUUULLUULLL

end HeunSpectralTrees.Finite.High.Generated

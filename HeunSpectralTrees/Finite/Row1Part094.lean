module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e04c622e06342638116c686b4263031a116b14358c2131a1ad08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨875000000,906250000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c6263132e063026381163031a13818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUULLLULLU row1_ULUUUULUUUULULUULLLULLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULULLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨968750000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604c7022c6263110c606b4271b8d06303181358c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULULLUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨937500000,968750000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c63026350631318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULULLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULULULLUU row1_ULUUUULUUUULULULULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce26c732c627116313188b0c627116313188b6313188b81c098c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULULULLU row1_ULUUUULUUUULULULULULLL

end HeunSpectralTrees.Finite.High.Generated

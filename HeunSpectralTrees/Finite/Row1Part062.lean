module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULLLUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨140625000,148437500⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084c686b1422c56308630bd8426b14358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULLLUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨140625000,148437500⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684e07022c686b427031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULLLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUUULULLLUU row1_ULUUUULUUUULULUUULULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e063026c62638132c6863427031811634358a131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUUULULLLU row1_ULUUUULUUUULULUUULULLLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULLUU : Verified 1 ⟨⟨1143880208,1148437500⟩,⟨125000000,128906250⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d68c46a32d71346a3898194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULLUL : Verified 1 ⟨⟨1139322916,1143880208⟩,⟨125000000,128906250⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c686e263032e2631371318990c686b88363435c19635358c29b1898c54c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,128906250⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLULUULLUU row1_ULUUUULUUUULULUULLULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULLL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,128906250⟩,⟨937500000,968750000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632c7363590c7036389973189b9c4c84f46319631a31188ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,128906250⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLULUULLU row1_ULUUUULUUUULULUULLULUULLL

end HeunSpectralTrees.Finite.High.Generated

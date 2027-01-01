module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUUUULLU : Verified 1 ⟨⟨1139322916,1143880208⟩,⟨121093750,125000000⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cf48e3718631b18c22fbd146381b1c4c3818c0dc632116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUUUULLL : Verified 1 ⟨⟨1139322916,1143880208⟩,⟨121093750,125000000⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c48c687bc22e7a471b8c318d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUUUULL : Verified 1 ⟨⟨1139322916,1143880208⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUUUULUUUUUULLU row1_ULUUUULLUUUUUUULUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUUUUUU : Verified 1 ⟨⟨1137044270,1139322916⟩,⟨121093750,125000000⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d7106c686b832d7107131a836b883898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUUUUUL : Verified 1 ⟨⟨1134765624,1137044270⟩,⟨121093750,125000000⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e06c7032c6063437031a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUUUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨121093750,125000000⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUUUULUUUULUUUUUU row1_ULUUUULLUUUUUUULUUUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUUUUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨121093750,125000000⟩,⟨968750000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c70363194c703638197031a1b818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨121093750,125000000⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUUUULUUUULUUUUU row1_ULUUUULLUUUUUUULUUUULUUUUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e06c632c60630363194c6863437038196b5b1898c4c31a18d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c6263110c62716381318886c617388730b89c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e2710e616313886e263107131a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULULLULUU row1_ULUUUULUUULULLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610e263086c636b582c617308630b98436b5b898ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULULLULU row1_ULUUUULUUULULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULULLUU row1_ULUUUULUUULULLUL

end HeunSpectralTrees.Finite.High.Generated

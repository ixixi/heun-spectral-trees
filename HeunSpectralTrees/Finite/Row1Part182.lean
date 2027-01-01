module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c626c632c62631373190d706313630381963181318c09b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULULLUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c627110c62711631318886c6a6b506b535a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c562a0e27163138886c62635063131a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULULULLUU row1_ULUUUULUUULULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c6a0c6a6b506c702638132d6a6b506b1535a8370318131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULULULLU row1_ULUUUULUUULULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULULULU row1_ULUUUULUUULULULL

end HeunSpectralTrees.Finite.High.Generated

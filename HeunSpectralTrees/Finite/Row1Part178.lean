module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULLUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c7a6310631318816e716b150738b89c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e2c627110c62711638d38886c62635063531a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULUUULLUU row1_ULUUUULUUULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d62a0c6a6b1506c702638132d6862b142630b181853630318131818c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULUUULLU row1_ULUUUULUUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1af0c72c7631863194c636b5863196b184358a1b181c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac63614c62617b18c318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULUULUU row1_ULUUUULUUULUULUL

end HeunSpectralTrees.Finite.High.Generated

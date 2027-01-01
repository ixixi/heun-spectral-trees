module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULLUU : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e348c6170630b882630b18831858c4132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULLUL : Verified 0 ⟨⟨1162500000,1171875000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0e1684e170630b8826d6286b184262b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULULUULLUU row0_ULUUUULUUUULULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1a8d606d6070b434c686b426b4358a132e7a46b035c1b5c18c2e0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULULUULLU row0_ULUUUULUUUULULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 13) (bits := 0x1fce6e73450a14288)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUULUU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e4d710630b8422c62722630b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUULUL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0d704d686b422c6170630b18826b143158c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLUUUUULUU row0_ULUUUULUUULLUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUULL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0d604c6063422d686b826b435a116c636b435c19639b5a18c2e10ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLUUUUULU row0_ULUUUULUUULLUUUUULL

end HeunSpectralTrees.Finite.High.Generated

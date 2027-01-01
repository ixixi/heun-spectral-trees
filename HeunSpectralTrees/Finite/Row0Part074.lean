module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULUUUU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e602e6313814c6271171318886313188b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULUUUL : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d0f11704c62717318886313188b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULUUU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULUUUULUUUU row0_ULUUUULUUUULUUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULUULU : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨164062500,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e610e616313884e61713887138b189c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULUULL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨156250000,164062500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2e7110c627117318884c62717318886313188b98c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULUUL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUUULUUUULUULU row0_ULUUUULUUUULUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUUULUUU row0_ULUUUULUUUULUUUULUUL

end HeunSpectralTrees.Finite.High.Generated

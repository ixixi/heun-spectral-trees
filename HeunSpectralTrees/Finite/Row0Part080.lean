module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULLLUU : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6163084c616308630b98426d686b18426b143158c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULLLUL : Verified 0 ⟨⟨1162500000,1171875000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684d62862b18426c686b436b435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULLLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUULLLUU row0_ULUUUULUUUULUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULLLLU : Verified 0 ⟨⟨1171875000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d6284d62862b18426c686b436b435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULLLLL : Verified 0 ⟨⟨1162500000,1171875000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c686c686b434e0630363031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULLLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUULLLLU row0_ULUUUULUUUULUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUUULLLU row0_ULUUUULUUUULUUULLLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULUUUU : Verified 0 ⟨⟨1153125000,1162500000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cf48e16870b82630b831c58c4132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULUUUL : Verified 0 ⟨⟨1143750000,1153125000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc0c62686e26070b834d6308630b1842630b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULLLULUUUU row0_ULUUUULUUUULLLULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188d606d6073034d686b436b4358c21a2f71a6b03981b8981c2e0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLULUUU row0_ULUUUULUUUULLLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188c46c46b034c686b426b4358a132e7a6a3981b5818c4d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULULL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e26c6234c60634363435a1a2c6271311b11ac0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLULULU row0_ULUUUULUUUULLLULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLLULUU row0_ULUUUULUUUULLLULUL

end HeunSpectralTrees.Finite.High.Generated

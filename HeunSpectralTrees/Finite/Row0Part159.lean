module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c2c627110c70271163031a1318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c2c7027110c702631163031a131c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULUULLLUU row0_ULUUUULULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0d606e16870b8434d686b1426b4358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLLLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c617030a6c60634263031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULUULLLLUU row0_ULUUUULULUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac56c60630b4c62631532c623623181a70315b1a18d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULLLLU row0_ULUUUULULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULUULLLU row0_ULUUUULULUULLLL

end HeunSpectralTrees.Finite.High.Generated

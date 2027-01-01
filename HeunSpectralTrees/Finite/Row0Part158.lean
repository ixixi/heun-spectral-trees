module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084e063422c616318630b18426b143158a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c684c622c606b427031a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULLUUUU row0_ULUUUULULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084c6063422c616318630b8426b143158c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨500000000,562500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c684c7022d606b427031a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULLUULU row0_ULUUUULULUULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULUULLUUU row0_ULUUUULULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1af48c463036b03581a2f9cca10f399446b431858c61385e18c2e109bce65014)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULUULLUU row0_ULUUUULULUULLUL

end HeunSpectralTrees.Finite.High.Generated

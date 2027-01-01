module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 13) (bits := 0x1e21638ca631239a1c0c0e07084cbc4d18c4e0c7086bc44279c68865342)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUULULU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18c4e630389a116c68638827388b89c4e22c3189e658c2c702638116132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUULULL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c686c63434c62731843858e2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUULUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUULULU row3_UULUUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUULUU row3_UULUUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1e2428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLUULU row3_UULUUULLUULL

end HeunSpectralTrees.Finite.High.Generated

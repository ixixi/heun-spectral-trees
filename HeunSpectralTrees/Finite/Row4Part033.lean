module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUUU : Verified 4 ⟨⟨1045898437,1062500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1e242c630b032)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUULU : Verified 4 ⟨⟨1029296875,1045898437⟩,⟨46875000,62500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4e2c50c630b6b89c5a75b18c2d1631538886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUULLUU : Verified 4 ⟨⟨1029296875,1045898437⟩,⟨39062500,46875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae2716c61631343810b4d6a20)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUULLUL : Verified 4 ⟨⟨1029296875,1045898437⟩,⟨31250000,39062500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18c62686c70232c462163535cc28318a831d09c40b4e38910)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUULLU : Verified 4 ⟨⟨1029296875,1045898437⟩,⟨31250000,46875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUULUUUULLUU row4_UULUUULLUULUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUULLL : Verified 4 ⟨⟨1029296875,1045898437⟩,⟨31250000,46875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c54e22d610)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUULL : Verified 4 ⟨⟨1029296875,1045898437⟩,⟨31250000,46875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULLUULUUUULLU row4_UULUUULLUULUUUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUUL : Verified 4 ⟨⟨1029296875,1045898437⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUULUUUULU row4_UULUUULLUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLUULUUUUU row4_UULUUULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 11) (bits := 0x18c4c622c61712388a75062b18ad38816d630a6b0b43185a5a132f116353410)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLUULUUUU row4_UULUUULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1a8e602c6160718594d6a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULLUULUUU row4_UULUUULLUULUUL

end HeunSpectralTrees.Finite.High.Generated

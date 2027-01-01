module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨46875000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6063016e371971b8c84c616303180b630b1818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨31250000,46875000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0f782e7071b8c14c6071b88173038dc60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLLLUUUUU row0_ULULUULLLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c602c6063014c63016303180a0c60630b6303185a630b185b9e18e06502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLLLUUUU row0_ULULUULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUULUU : Verified 0 ⟨⟨918750000,937500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0e702e271071b8c14d68703180b71b8cb8dc6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUULUL : Verified 0 ⟨⟨900000000,918750000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0e702e271071b8c14d68630b6b185b58c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUULU : Verified 0 ⟨⟨900000000,937500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLLLUULUU row0_ULULUULLLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6063014c616303180a0c630b6303185a63185b1818c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLLLUULU row0_ULULUULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLLLUUU row0_ULULUULLLLUUL

end HeunSpectralTrees.Finite.High.Generated

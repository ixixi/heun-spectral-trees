module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨31250000,62500000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c63014e216310a0e1630b630b185a630b185b1858c602d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨31250000,62500000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c614c63120e363185a635b18c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLLUULUU row0_ULULUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c6163180a0c6b70b185a63185b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d4c630a0c630a6b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLLUULLU row0_ULULUULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLLUULU row0_ULULUULLLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad48e170a71063188b18822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLULUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e2f10c63117084c61630a63131888631318c08b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLLULUU row0_ULULUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,31250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce0e263102c627106b85385c2814c631117135c29c0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨0,31250000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLLULU row0_ULULUULLLULL

end HeunSpectralTrees.Finite.High.Generated

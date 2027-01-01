module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e20c63022e1630a630b185071b1c2d318d8c616814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7022c630a6318506318d3858c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLLLULU row0_ULULUULLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLLUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae14d70a0c6263117318884c61630a630b185063180b18c05318c058c602822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLLULU : Verified 0 ⟨⟨900000000,937500000⟩,⟨15625000,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c63016303180a63180b1818c0504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLLULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨0,15625000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e14d70a0c61630a631318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLLUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLLLLULU row0_ULULUULLLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLLU : Verified 0 ⟨⟨900000000,975000000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLLLLUU row0_ULULUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨0,31250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c682e271063131c2814c6873881631318831c298e140a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨0,31250000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLLLLU row0_ULULUULLLLLL

end HeunSpectralTrees.Finite.High.Generated

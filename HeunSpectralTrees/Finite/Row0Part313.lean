module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLULU : Verified 0 ⟨⟨900000000,937500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e22c627110f631a631d1631b18d3d8c6884c6a6315063131cb1e98c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLULLU : Verified 0 ⟨⟨900000000,937500000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18f4d631a0c636b5a631b5ad04)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLULLL : Verified 0 ⟨⟨900000000,937500000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0f631a6318d1631b18d3d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULULLULLU row0_ULULUULULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULULLULU row0_ULULUULULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLLU : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c626e07032c6a6b1850635358a837131a8318dc4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLLL : Verified 0 ⟨⟨900000000,937500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e06c632c6175062b1a836bc31a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULULLLU row0_ULULUULULLLL

end HeunSpectralTrees.Finite.High.Generated

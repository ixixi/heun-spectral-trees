module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1cafa610f7031a7d170358a131c0c29bd8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULLUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ae50e26163138884c70617130b1c09c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULLUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨375000000,500000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c604e20e263102d6862b427031a117b18d31858c2884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULLUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨375000000,500000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22e7110c606b42631811631318c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULLUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUULUUULLUULU row1_ULULUULUUULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULUUULLUUU row1_ULULUULUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ae2610e261638138884c5713087130b818d098c4426e06b14270358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULULUULUUULLUU row1_ULULUULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d63584fa2c6362b843181c05a6381c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULUUULLU row1_ULULUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULUUULU row1_ULULUULUUULL

end HeunSpectralTrees.Finite.High.Generated

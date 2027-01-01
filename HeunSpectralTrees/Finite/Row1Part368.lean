module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e10e17084c7196318c8638cb1c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e10e17084c719638c8638cb1c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULULUULUU row1_ULUUUULLULULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUULLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e10e17084c63116318886318cb18c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e10c716318886e170863188b18c6434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULULUULLU row1_ULUUUULLULULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULULUULU row1_ULUUUULLULULUULL

end HeunSpectralTrees.Finite.High.Generated

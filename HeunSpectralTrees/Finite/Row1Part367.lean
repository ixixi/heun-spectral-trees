module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUULUU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2e14c61630b0c626313631318982e06319630b1858630b185b1858e22c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c63132c636318990c63631899631b18c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUULU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULULUUULUU row1_ULUUUULLULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUULLU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263038d10e06302630b1850630b18d318d8c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263510c626303850631531858c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULULUUULLU row1_ULUUUULLULULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULULUUULU row1_ULUUUULLULULUUULL

end HeunSpectralTrees.Finite.High.Generated

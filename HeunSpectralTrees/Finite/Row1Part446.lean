module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULUUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c6063022d686b8426b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULUUUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686c606b434c606b4363035c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULUUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLULULUUUU row1_ULUUULLLULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c606c63034c63037031a1a2e0634363035a1a7031a1b181ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLULULUUU row1_ULUUULLLULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0e32e37194e371a71b8d10e371a731899738b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLULULUU row1_ULUUULLLULULUL

end HeunSpectralTrees.Finite.High.Generated

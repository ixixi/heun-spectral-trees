module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUULUU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c62b4c63631a2e0630263031a1362b81b818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c6b6b81a631b1ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUULU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUUUUULUU row1_ULUUUULLULUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6e34f71a2c63631a631b18d10c63631a631b18d163131c09b18d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUUUUULU row1_ULUUUULLULUUUUUULL

end HeunSpectralTrees.Finite.High.Generated

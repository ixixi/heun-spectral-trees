module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e02e0631a63190c626b186319731bde831818c84c763187031b158c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c2c606c60701630b0c60701630b7383180b1818584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUUULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c620e7106e71063032c6a63150713188371318839c190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUUULLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,437500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce0c606c60632e063026313631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUUUULLU row0_ULUUULUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULUUUUULU row0_ULUUULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULUUUUUU row0_ULUUULUUUUUL

end HeunSpectralTrees.Finite.High.Generated

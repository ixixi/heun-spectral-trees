module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUULUU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c602c6063014e2631063138c171b8c318d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUULUL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c602c6063014e7071388163138c31898c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUULUULUU row0_ULULUULLUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6063016c70163031c0b4c70163031c0b63180b9c1ce205a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUULUULU row0_ULULUULLUULUULL

end HeunSpectralTrees.Finite.High.Generated

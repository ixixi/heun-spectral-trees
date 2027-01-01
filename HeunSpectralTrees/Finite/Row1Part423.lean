module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c6063022e2170b026385b1c2c31c2d8e16116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e3786b022e170870b8426b85b1c2c31c2d8e16116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUULUUULUU row1_ULUUULLUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUULLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e371871b822c6216310a633185b98c2c35c2d8e16116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c44e1630870b8c22c6170870b842738b898c44389c45ac616116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUULUUULLU row1_ULUUULLUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUULUUULU row1_ULUUULLUULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e6231136318c5a288)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated

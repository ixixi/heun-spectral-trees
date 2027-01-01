module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e22c6063c263110c626bd0738817b1c318dac61318d8f0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ad6c63790c6379631b1c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e06c632c60631363190c686343703196b435a1b1818c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULUULUUULUUU row1_ULUUULUULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec2c63790c63639631b18c84c76318631b58c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULUULUUULUU row1_ULUUULUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec610c6163b084c68631c22f61631bca631b1cb18d8c6507b18d318dad6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULUULUUULU row1_ULUUULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULUULUUUU row1_ULUUULUULUUUL

end HeunSpectralTrees.Finite.High.Generated

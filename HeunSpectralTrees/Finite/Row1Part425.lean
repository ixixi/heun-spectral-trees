module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ec2c63790c63719631b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e34c632e271363190c6063136389963035a1b818c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLULUUULUUU row1_ULUUULLULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUULUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c63790c63796381b18c84d6308630b8d8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULUUULUU row1_ULUUULLULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0c563084e063422c6173087138b189c6426343158c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULUUULU row1_ULUUULLULUUULL

end HeunSpectralTrees.Finite.High.Generated

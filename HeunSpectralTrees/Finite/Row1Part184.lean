module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63794c637970381b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4f631a0c6363502c62635063131a836b5b9c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6c620c702c6a6bd07b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULULLLLU row1_ULUUUULUUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULULLLU row1_ULUUUULUUULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c616d68630b4c4630b6303181a2c5630b6303185a631b118c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c606c6063034c63623181a2c6363181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUUUUUUUU row1_ULUUUULUUULLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c46c60630b4c636315a0c63631a631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c63631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUUUUUULU row1_ULUUUULUUULLUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUUUUUUU row1_ULUUUULUUULLUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

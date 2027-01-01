module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63790c6379631bc84f786319631b18c318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUULULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c630c61630b6b1584c636318631b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e063034c63631a2c462b630b185a631b118c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUUULULU row1_ULUUUULULUULUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULUUULUU row1_ULUUUULULUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac50c57b084c6363017bc318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,171875000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63790c6379631b18c84e3787bc1631b18c3de0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULUUULLU row1_ULUUUULULUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULUUULU row1_ULUUUULULUULUUULL

end HeunSpectralTrees.Finite.High.Generated

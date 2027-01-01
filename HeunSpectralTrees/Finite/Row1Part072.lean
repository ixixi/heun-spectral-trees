module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨136718750,140625000⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec2c61630b0d630b630b18584c63719631b18c8631b18cb89858c4e22c26)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULUUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨136718750,140625000⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6173084c57308630b8de426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULUU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨136718750,140625000⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLUUULUUU row1_ULUUUULUUUULULUULLUUULUUL

end HeunSpectralTrees.Finite.High.Generated

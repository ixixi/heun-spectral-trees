module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c606e063434c703703181a2c61630b630b185a63185b1818c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULULULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a4c61630a2d70a70b1852630b1188516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULULULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684e063022d686b184263435a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLUULULULU row1_ULUUUULULULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULULLUULULUU row1_ULUUUULULULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e32c6363194c63631963185b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06e063434c636381a2c7136315973189b158c2ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULULLUULULLU row1_ULUUUULULULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLUULULU row1_ULUUUULULULLUULULL

end HeunSpectralTrees.Finite.High.Generated

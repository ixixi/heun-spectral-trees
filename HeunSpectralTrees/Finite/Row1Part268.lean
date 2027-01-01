module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d62a6d62a6b1530d68630b62b4318185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c62b4c63631a0c63718631b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c70363194c63631963185b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLUUUUULU row1_ULUUUULULULLUUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULULLUUUUUU row1_ULUUUULULULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac50c57b084c60630b6b43185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,171875000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2f790e379631bc84f787bc1631b8c3de0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULULLUUUULU row1_ULUUUULULULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLUUUUU row1_ULUUUULULULLUUUUL

end HeunSpectralTrees.Finite.High.Generated

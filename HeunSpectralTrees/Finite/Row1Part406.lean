module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULLUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c70363194e063036381963031a1b818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULLULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d63106c6063432d68630b1843634358c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c686c7032c60634370318194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUUULLULU row1_ULUUULLUUUUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUUULLUU row1_ULUUULLUUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63794c6363196381b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c70363194e063036381963031a1b818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUUULLLU row1_ULUUULLUUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUUULLU row1_ULUUULLUUUUULLL

end HeunSpectralTrees.Finite.High.Generated

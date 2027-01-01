module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULLUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c7036381a63181b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c604c6063022c60626b4318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUULULLUU row1_ULUUULLUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c604c6063022c60634171b5a0a0c636319631b18ca631b18cb18d8e06502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUULULLU row1_ULUUULLUUULULLL

end HeunSpectralTrees.Finite.High.Generated

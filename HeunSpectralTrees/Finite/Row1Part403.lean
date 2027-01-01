module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUULUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e06c632c60630363194c6863437038196b8835c41b1818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUULULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c610c6173886d7107318832c617388738b189c437131843185cc2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUULULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d7106c6363582d630862b1843635b5c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUULUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUUUULULU row1_ULUUULLUUUUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUUUULUU row1_ULUUULLUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c2c63794c63631970381b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc630c632c6363587038194c6b6b9870318196b883898c41b1a18d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUUUULLU row1_ULUUULLUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUUUULU row1_ULUUULLUUUUUULL

end HeunSpectralTrees.Finite.High.Generated

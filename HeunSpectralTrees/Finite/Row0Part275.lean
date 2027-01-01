module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUULUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c636319631b18ca0c6379631b18ca631b18cb18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUULULU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cf0c632e371863194f63186319631b18c38d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUULULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c632f7863194d7863197b18c3de0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUUULULU row0_ULUUULLLUUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLUUUULUU row0_ULUUULLLUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f614c61631bca0c617b0a630b18de506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6363194c6379631b18ca0e361630318ca630318cb5a18c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLUUUULLU row0_ULUUULLLUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUUUULU row0_ULUUULLLUUUULL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c630e063032c636358631b18c14c6b6b58630318196b5b58ac31adad60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e30c632c63631870318194c6363187031819631b1ac31818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLUUUUULUU row0_ULUUULLLUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c632f631863194f63186319631b18c3818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUULLL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c63631963181b1c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLUUUUULLU row0_ULUUULLLUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUUUUULU row0_ULUUULLLUUUUULL

end HeunSpectralTrees.Finite.High.Generated

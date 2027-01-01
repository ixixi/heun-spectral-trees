module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20d7106c6863132c62631063131a83638131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626e27132c6263813631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLLLUUUU row0_ULUUUULULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6c6363190c636319713189b9cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLLLUUU row0_ULUUUULULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c630d6b631bc84c63631970381b18c870381b18cb1a18d0d8c0c606424)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLLLUU row0_ULUUUULULLLLUL

end HeunSpectralTrees.Finite.High.Generated

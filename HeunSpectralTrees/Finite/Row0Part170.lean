module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c2c70263110d710631163031a131c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c70263110e710631163131a831c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULLULUUUU row0_ULUUUULULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63790c63639631389b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLULUUU row0_ULUUUULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec610f61631bc84c63797139b18c870381b18cb1a18d0dc0c6424)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLULUU row0_ULUUUULULLULUL

end HeunSpectralTrees.Finite.High.Generated

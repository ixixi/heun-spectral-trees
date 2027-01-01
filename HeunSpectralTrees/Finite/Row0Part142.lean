module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULUUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c60614c606163431ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c602c763086b414c763106b41630b9843d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULLULUUU row0_ULUUUULUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c60614c60616b43180a0d62a62b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLULUU row0_ULUUUULUULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c2c636394c63639631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af0c682c6363186bc14c6363186bc1631b18c31d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULLULLUU row0_ULUUUULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec2c6063194c60796b831a0a0c5630a630b1d8502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLULLU row0_ULUUUULUULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULLULU row0_ULUUUULUULLULL

end HeunSpectralTrees.Finite.High.Generated

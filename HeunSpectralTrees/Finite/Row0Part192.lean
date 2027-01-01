module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c626e263130e26313631318982c6263136313188986313189b189ac614c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLUUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6b2c6363990c736399639b1c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULULLLUUU row0_ULUUUULLULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLULU : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae34e371a0f71a71b8d02e2631363131898713189b1898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e32c6363190c636319631b1cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULULLLULU row0_ULUUUULLULULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULULLLUU row0_ULUUUULLULULLLUL

end HeunSpectralTrees.Finite.High.Generated

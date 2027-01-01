module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c7026c6263132c616308630b98436b14358a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626e07032d6286b14363431a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLULLLUU row0_ULUUUULULLULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63790c6363196313189b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLULLLU row0_ULUUUULULLULLLL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULULUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163084e7173887388b1898c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULULUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c610c6163084e717388738b9c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLUUULULUUU row0_ULUUULLLUUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULULUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0e17084c616308630b9c426c616308630b1842630b9c439c5ce2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUULULUU row0_ULUUULLLUUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULULLU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163086d71063131a832d708630b9c43630b18439c5ce2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULULLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163086d6871318832d68630b18436b8431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUULULLU row0_ULUUULLLUUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUUULULU row0_ULUUULLLUUULULL

end HeunSpectralTrees.Finite.High.Generated

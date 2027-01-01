module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684c616308630b18426d6870b1842630b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163086d68630b18434d68630b18436b8431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUULLLUU row0_ULUUULLLUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLLLU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686c606b432d68630b18436b431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLLLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686c6063432c606b184363035a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUULLLLU row0_ULUUULLLUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUUULLLU row0_ULUUULLLUUULLLL

end HeunSpectralTrees.Finite.High.Generated

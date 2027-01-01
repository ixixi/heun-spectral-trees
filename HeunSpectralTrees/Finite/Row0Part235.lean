module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b4c61630b630b185a0c6162b630b185a630b185b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6d62b4d6b630b185a0c63631a631b158ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLULULUU row0_ULUUULULLULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6c61630b4c61630b630b185a0c63630b15a62b5b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c63635a0f631a63b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLULULLU row0_ULUUULULLULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULLULULU row0_ULUUULULLULULL

end HeunSpectralTrees.Finite.High.Generated

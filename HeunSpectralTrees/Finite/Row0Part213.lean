module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c7794f61631b1ca0c7631a631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6c6162b4c562b630b185a0c636b1a631b15ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULUULLULLUU row0_ULUUULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec634c63631a0c63a7b18d02d630a63b185063131e816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUULLULLU row0_ULUUULUULLULLL

end HeunSpectralTrees.Finite.High.Generated

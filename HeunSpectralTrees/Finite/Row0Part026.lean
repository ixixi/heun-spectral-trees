module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ec634c763a2c7639631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e063014c61630a6e0701630b630381b1818ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLUULLLUUU row0_UUULUULLUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,562500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6c61630b4c616b630b185a0c617bca7b0b1de506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLUULLLUU row0_UUULUULLUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c6263116c61630a630b18530f63a7139963b18d3d8e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨500000000,562500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c6a6d6b630b5a0c61630a630b18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLUULLLLU row0_UUULUULLUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLUULLLU row0_UUULUULLUULLLL

end HeunSpectralTrees.Finite.High.Generated

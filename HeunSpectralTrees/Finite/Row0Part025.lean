module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c626c6a63130c5630a730b630b18539c584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6063014c61630a6e063016303180a630b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨562500000,625000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac614d630a6c61630a6b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLUULLUULU row0_UUULUULLUULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLUULLUUU row0_UUULUULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c56c62630b0e2711630b71388b98584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e14c6a6d630a63530c61630a630b1853630b818c0531858c2984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLUULLULU row0_UUULUULLUULLULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLUULLUU row0_UUULUULLUULLUL

end HeunSpectralTrees.Finite.High.Generated

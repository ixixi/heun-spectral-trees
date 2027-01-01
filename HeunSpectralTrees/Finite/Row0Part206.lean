module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c2e0616c606301630380b4c606301630380b6343180b1a18c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae0d706c686b432e7071318836b835c194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c686c6063032d686b8363431a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUUULULLUULU row0_ULUUULUUULULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULUUULULLUUU row0_ULUUULUUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b0c61630b630380b818584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c2e2616c6263137138990c60630370381963435a1b1818c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULUUULULLULU row0_ULUUULUUULULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUULULLUU row0_ULUUULUUULULLUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e02c607016c6063016303180b4c6063016303180b6303180b1a18c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e02c6063016c6063016303180b4c6063016343180b6303180b5a18d05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULUULULUUU row0_ULUUULULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b0c61630b630380b181c0584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616e061630388b0c61630380b6303180b1818c0584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULUULULULU row0_ULUUULULUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUULULUU row0_ULUUULULUULULUL

end HeunSpectralTrees.Finite.High.Generated

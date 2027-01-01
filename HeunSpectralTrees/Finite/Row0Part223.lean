module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b4c61630b70380b181c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c617030b4c6170380b70380b1818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULUULULLUU row0_ULUUULULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b0c61630b630b18584d6b630b1858630b185b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUULULLU row0_ULUUULULUULULLL

end HeunSpectralTrees.Finite.High.Generated

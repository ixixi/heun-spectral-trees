module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b4c61630b7030b8185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c6063037038194c6063037038196303181b1818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULUUULULLLUU row0_ULUUULUUULULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c56c61630b0c61630b630b818584d6362b5862b15b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUULULLLU row0_ULUUULUUULULLLL

end HeunSpectralTrees.Finite.High.Generated

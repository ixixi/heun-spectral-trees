module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ad6c6162b4c6162b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6070363194c60630363196343181b181c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULUUULUULLUU row0_ULUUULUUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ef2c636390c63639631b18c84c636b186b1b15ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUULUULLU row0_ULUUULUUULUULLL

end HeunSpectralTrees.Finite.High.Generated

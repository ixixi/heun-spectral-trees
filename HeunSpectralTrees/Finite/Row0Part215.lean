module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c622c63a63110e271713886f63a63d163b18d318e88631388b189c4430)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨437500000,500000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2e27110c6173086c6271163131888738839c0b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUUUUUU row0_ULUUULULUUUUUL

end HeunSpectralTrees.Finite.High.Generated

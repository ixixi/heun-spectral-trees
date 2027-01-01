module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULUUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac70e02c63713586bc14c636350638171389b189c4c31d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULUULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac6e2730c607032c62631363531a987138831c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULUULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec630c632e262b6313898631b58c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULUUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULULUULU row0_ULULUULULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULULUUU row0_ULULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac60614c6173c318ca0c62a62b1a18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULU : Verified 0 ⟨⟨900000000,975000000⟩,⟨187500000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULULUU row0_ULULUULULUL

end HeunSpectralTrees.Finite.High.Generated

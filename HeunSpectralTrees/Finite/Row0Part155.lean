module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULUUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d62a0c6063422c5630a63d318886b4358a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c7022d6286b14263031a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULULUUU row0_ULUUUULULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d62a0c6063422c5630a630bd8506b14358a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c7022d6286b184263031a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULULULU row0_ULUUUULULUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULUULULUU row0_ULUUUULULUULULUL

end HeunSpectralTrees.Finite.High.Generated

module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6173084c686b18422c56308630b9842634358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLUUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d6284e063422c686b1427031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULLLLUUU row1_ULUUUULUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e0614e061634380a0c617030a63030b5a1c0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULLLLUU row1_ULUUUULUULLLLUL

end HeunSpectralTrees.Finite.High.Generated

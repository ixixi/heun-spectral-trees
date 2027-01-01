module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac50c686c5630862b1434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c56e2617130b0c62617030b6313188b189c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULLLUUUU row0_ULUUUULULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0e06d6286b1434c63630381a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLLUUU row0_ULUUUULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c607034f631a2d6362b5862b15b1858c2c27031a1318c0994)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLLUU row0_ULUUUULULLLUL

end HeunSpectralTrees.Finite.High.Generated

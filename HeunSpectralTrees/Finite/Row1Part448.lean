module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6e07034e27132c62862b18427031e116314315ec213818d08b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec634c632e063027031a136381318994)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLLUUUU row1_ULUUULLLLUUUL

end HeunSpectralTrees.Finite.High.Generated

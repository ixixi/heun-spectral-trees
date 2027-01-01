module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLUUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce0c632c763187b1c14c7631870319731b9cc31c18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4f631a0c6263d02c63631a631b1ad07b1d318d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620e7102c7a7b18d063131e814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLUUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULLLUULU row1_ULUUULULLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULULLLUUU row1_ULUUULULLLUUL

end HeunSpectralTrees.Finite.High.Generated

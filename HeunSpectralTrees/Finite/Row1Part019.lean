module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c50e075638131b084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ac6254e2638127110e26389063816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨281250000,312500000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c4c63024c62631388a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,281250000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18ae0614c6263150738814e063c2631163b18531858ac6831898c740a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUUUULUULUU row1_ULUUUUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨281250000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c0c614e0630263114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUULLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,281250000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c2c7631863014c6362b81a62b1b1858c2d0631c318d8c6114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUUUULUULLUU row1_ULUUUUUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c0c2c60614c62a631b1d85071318e814c70262b818522)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUUUULUULLU row1_ULUUUUUULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUUUULUULU row1_ULUUUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUUUULUUU row1_ULUUUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c4e2d62a7530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18ae0614c7022c7061738831c0a62b818510e0630a7030b1c1c05071318a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUUUULULU row1_ULUUUUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUUUULUU row1_ULUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1cc6c2e27136390c630263038185063881631318a83180b4e063431a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac750c7562b5bc84c7022)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUULL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUUUULLU row1_ULUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUUUULU row1_ULUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUUUUU row1_ULUUUUUUL

end HeunSpectralTrees.Finite.High.Generated

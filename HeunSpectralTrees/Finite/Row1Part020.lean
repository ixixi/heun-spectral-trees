module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ac70c562b184e0632d62870362b18984318a1a63813190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e04c2e07031a7110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUUULUU row1_ULUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4ac702614c626163031853188a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e04e02c686b1426b814e0634263116b143158c213818c08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUUULLUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUUULLUUUU row1_ULUUUUULLUUUL

end HeunSpectralTrees.Finite.High.Generated

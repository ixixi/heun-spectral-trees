module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e2793288e0635b58c2c27c48a063438de5c4c7b2138fa48432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e04e22f02716e06b142781170358a1388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c70a0c622631171318884c56287130b189c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e20c6271170b8504d628630b898422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUULULUUULUU row1_ULULUULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c50c573084e0631422d628630b189c44270358a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULULUULULUUULU row1_ULULUULULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULULUUUU row1_ULULUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c7034fa2e36163035a1b81c0ca0fa6bd8502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULULUUU row1_ULULUULULUUL

end HeunSpectralTrees.Finite.High.Generated

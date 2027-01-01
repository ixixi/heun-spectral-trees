module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UUULLLUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ed632c616353898c84d6318ca713188b731cb1898dc2d4d6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLLULUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c4c631a2e63116c636b18426b85b18dc2d611631ba1385adac6108b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLLULUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ee632c76b8426ba131c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLLULU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row5_UUULLLULUU row5_UUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row5_UUULLLULL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1fc84e3ca71f2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLLUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row5_UUULLLULU row5_UUULLLULL

set_option maxHeartbeats 20000000 in
theorem row5_UUULLLU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row5_UUULLLUU row5_UUULLLUL

set_option maxHeartbeats 20000000 in
theorem row5_UUULLLL : Verified 5 ⟨⟨773437500,902343750⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1f84f7b85ac22e170b196)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLL : Verified 5 ⟨⟨773437500,1031250000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row5_UUULLLU row5_UUULLLL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUUUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18ae063614c63562b143181b80a0f102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUUULU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c50c570284)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUUULL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c6ad6a86314363194d71063437117130b189c4395c4c21b5c41c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUUUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row5_UULUUUULU row5_UULUUUULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UULUUUUU row5_UULUUUUL

end HeunSpectralTrees.Finite.High.Generated
